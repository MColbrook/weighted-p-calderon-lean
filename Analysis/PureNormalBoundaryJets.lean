module
public import CompactFlatJetGluing
public import Proof.CalderonN.TaylorJetSymmetry
import Mathlib.Tactic
/-! Pure normal boundary jets determine ALL native one-sided Taylor jets.
The first proof is an attributed localized, vector-target adaptation of the
private jet_zero_of_normalJets_zero proof in pinned OpenAICalderon
ClosedHalfSpaceExtension, commit606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause. Its permutation/Taylor derivative proofs are reused unchanged.
The only changes are a general normed real vector target and an OPEN
parameter patch: the induction uses actual zero germs on that patch.
No ambient extension, mixed-jet or gluing certificate is supplied.
New adaptation/assembly: Codex AI. Original pinned port is unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDerivWithin_zero_of_normal_jets_zero_on {f : P × ℝ → F}
    (O : Set P) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hZero : ∀ (k : ℕ) p,p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) (fun _ => (0,1)) = 0) :
    ∀ (k : ℕ) p,p ∈ O → iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) = 0 := by
  let S := lowerHalfSpace P
  have hS := uniqueDiffOn_lowerHalfSpace (P := P)
  let J (k : ℕ) := iteratedFDerivWithin ℝ k f S
  have hInt : S ⊆ closure (interior S) := by
    dsimp only [S]
    rw [lowerHalfSpace,interior_prod_eq,interior_univ,interior_Iic,closure_prod_eq,closure_univ,closure_Iio]
  intro k
  induction k with
  | zero =>
    intro p hp
    ext v
    have he : v = fun _ => (0,1) := Subsingleton.elim _ _
    rw [he]
    exact hZero 0 p hp
  | succ k ih =>
    intro p hp
    have hMem : (p,(0 : ℝ)) ∈ S := ⟨mem_univ _,le_rfl⟩
    have hTangent (v : Fin (k+1) → P × ℝ) (hv : (v 0).2 = 0) :
        J (k+1) (p,0) v = 0 := by
      let L := ContinuousLinearMap.inl ℝ P ℝ
      have hL : MapsTo L univ S := fun z _ => ⟨mem_univ _,le_rfl⟩
      have hSeries : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f (ftaylorSeriesWithin ℝ f S) S :=
        hf.ftaylorSeriesWithin hS
      have hJ : HasFDerivWithinAt (J k) ((J (k+1) (p,0)).curryLeft) S (p,0) :=
        hSeries.fderivWithin k (by exact_mod_cast WithTop.coe_lt_top k) (p,0) hMem
      have hD := (hJ.comp p L.hasFDerivWithinAt hL).hasFDerivAt (by simp)
      have hE : J k ∘ L =ᶠ[𝓝 p] fun _ => 0 :=
        Filter.eventually_of_mem (hO.mem_nhds hp) (fun z hz => ih z hz)
      have hZ := hD.fderiv
      rw [hE.fderiv_eq] at hZ
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : (P × ℝ) [×k]→L[ℝ] F) p).fderiv] at hZ
      have hApply := congrArg (fun T : P →L[ℝ] ((P × ℝ) [×k]→L[ℝ] F) =>
        T (v 0).1 (Fin.tail v)) hZ
      have hvE : L (v 0).1 = v 0 := Prod.ext rfl hv.symm
      simpa only [ContinuousLinearMap.comp_apply,hvE,ContinuousMultilinearMap.curryLeft_apply,
        Fin.cons_self_tail,Pi.zero_apply,zero_apply] using hApply.symm
    have hAnyTangent (v : Fin (k+1) → P × ℝ) (i : Fin (k+1)) (hv : (v i).2 = 0) :
        J (k+1) (p,0) v = 0 := by
      have he := iteratedFDerivWithin_perm hS hInt hf
        (k+1) (p,0) hMem v (Equiv.swap 0 i)
      apply he.symm.trans (hTangent _ _)
      simpa only [Function.comp_apply,Equiv.swap_apply_left] using hv
    ext v
    let t (i : Fin (k+1)) : P × ℝ := ((v i).1,0)
    let n (i : Fin (k+1)) : P × ℝ := (v i).2 • ((0,1) : P × ℝ)
    have hv : v = t+n := by
      funext i
      simp [t,n,Prod.smul_mk]
    change J (k+1) (p,0) v = 0
    rw [hv]
    change (J (k+1) (p,0)).toMultilinearMap (t+n) = 0
    rw [MultilinearMap.map_add_univ]
    apply Finset.sum_eq_zero
    intro A _
    by_cases hA : A = ∅
    · rw [hA]
      change J (k+1) (p,0) ((∅ : Finset (Fin (k+1))).piecewise t n) = 0
      rw [Finset.piecewise_empty]
      change (J (k+1) (p,0)).toMultilinearMap (fun i => (v i).2 • ((0,1) : P × ℝ)) = 0
      rw [MultilinearMap.map_smul_univ]
      change _ • J (k+1) (p,0) (fun _ => (0,1)) = 0
      rw [hZero (k+1) p hp,smul_zero]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact hAnyTangent _ i (by simp [Finset.piecewise,hi,t])


theorem iteratedFDerivWithin_eq_of_normal_jets_eq_on
    (O : Set P) (hO : IsOpen O) (f g : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hg : ContDiffOn ℝ ∞ g (lowerHalfSpace P))
    (hEq : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (p,0) (fun _ => (0,1))) :
    ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) =
        iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (p,0) := by
  have hSub (k : ℕ) (p : P) :
      iteratedFDerivWithin ℝ k (f-g) (lowerHalfSpace P) (p,0) =
        iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0)-
          iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (p,0) :=
    iteratedFDerivWithin_sub_apply
      ((hf.contDiffWithinAt ⟨mem_univ _,le_rfl⟩).of_le (by simp))
      ((hg.contDiffWithinAt ⟨mem_univ _,le_rfl⟩).of_le (by simp))
      uniqueDiffOn_lowerHalfSpace ⟨mem_univ _,le_rfl⟩
  have hZero (k : ℕ) (p : P) (hp : p ∈ O) :
      iteratedFDerivWithin ℝ k (f-g) (lowerHalfSpace P) (p,0)
        (fun _ => (0,1))=0 := by
    rw [hSub]
    change iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) (fun _ => (0,1))-
      iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (p,0) (fun _ => (0,1))=0
    rw [hEq k p hp,sub_self]
  have hAll := iteratedFDerivWithin_zero_of_normal_jets_zero_on O hO (hf.sub hg) hZero
  intro k p hp
  exact sub_eq_zero.mp ((hSub k p).symm.trans (hAll k p hp))

end WeightedCalderon.InterfaceGluing
