module
public import CommonLocalMetricNormalJets
public import Proof.CalderonN.SmoothNormalJetExtension

/-! An explicit native lower-halfspace normal convention bridge.
The globally smooth normed-target transverse identity adapts the actual
pinned scalar iteratedDeriv_transverse_eq proof (OpenAICalderon606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause). A genuine compact cutoff proves the LOCAL open-patch version;
no ambient extension or jet certificate is supplied. Reflection t -> -t
has its literal (-1)^k factor, proved from the actual iterated derivative
composition theorem. Matrix/physical source instantiation is downstream.
New Codex AI; actual cutoff/germ/Mathlib attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedDeriv_transverse_eq_normed
    {f : P × ℝ → F} (hf : ContDiff ℝ ∞ f) (p : P) (k : ℕ) :
    iteratedDeriv k (fun t => f (p,t)) 0=
      iteratedFDeriv ℝ k f (p,0) (fun _ => (0,1)) := by
  let A := ContinuousLinearMap.inr ℝ P ℝ
  let H (q : P × ℝ) := f ((p,0)+q)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add contDiff_id)
  have hLine : (fun t : ℝ => f (p,t))=H ∘ A := by funext t;simp [H,A]
  rw [hLine,iteratedDeriv,A.iteratedFDeriv_comp_right hH 0 (by simp),map_zero]
  have hT : iteratedFDeriv ℝ k H 0=iteratedFDeriv ℝ k f (p,0) := by
    simpa only [H,add_zero] using
      (iteratedFDeriv_comp_add_left k (p,(0 : ℝ)) (0 : P × ℝ) (f := f))
  rw [hT]
  simp [A]

theorem lower_normal_within_eq_iteratedDeriv [FiniteDimensional ℝ P]
    (D : Set (P × ℝ)) (hD : IsOpen D) (f : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f D) (p : P) (hp : (p,(0 : ℝ))∈D) (k : ℕ) :
    iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) (fun _ => (0,1))=
      iteratedDeriv k (fun t => f (p,t)) 0 := by
  obtain ⟨χ,V,hχ,_hχc,hχD,hV,hKV,_hVD,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      ({(p,(0 : ℝ))} : Set (P × ℝ)) D isCompact_singleton hD (singleton_subset_iff.mpr hp)
  let H (q : P × ℝ) := χ q • f q
  have hfUniv : ContDiffOn ℝ ∞ f (univ∩D) := by simpa only [univ_inter] using hf
  have hHuniv : ContDiffOn ℝ ∞ H univ :=
    contDiffOn_cutoff_smul_of_open_patch univ D hD χ hχ hχD f hfUniv
  have hH : ContDiff ℝ ∞ H := contDiffOn_univ.mp hHuniv
  have hAt : H (p,0)=f (p,0) := by
    change χ (p,0) • f (p,0)=f (p,0)
    rw [hχone (hKV (mem_singleton (p,(0 : ℝ)))),one_smul]
  have hGerm : H=ᶠ[𝓝 (p,(0 : ℝ))] f := by
    filter_upwards [hV.mem_nhds (hKV (mem_singleton (p,(0 : ℝ))))] with q hq
    change χ q • f q=f q
    rw [hχone hq,one_smul]
  have hWithin : iteratedFDerivWithin ℝ k H (lowerHalfSpace P) (p,0)=
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) :=
    (hGerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
    (𝕜 := ℝ) hAt k
  have hLine : ContinuousAt (fun t : ℝ => (p,t)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hCurve : (fun t : ℝ => H (p,t))=ᶠ[𝓝 (0 : ℝ)] (fun t => f (p,t)) :=
    hGerm.comp_tendsto hLine.tendsto
  have hS := uniqueDiffOn_lowerHalfSpace (P := P)
  have hx : (p,(0 : ℝ))∈lowerHalfSpace P := ⟨mem_univ _,le_rfl⟩
  calc
    _ = iteratedFDerivWithin ℝ k H (lowerHalfSpace P) (p,0) (fun _ => (0,1)) :=
      congrArg (fun T : (P × ℝ) [×k]→L[ℝ] F => T (fun _ => (0,1))) hWithin.symm
    _ = iteratedFDeriv ℝ k H (p,0) (fun _ => (0,1)) := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hH.contDiffAt.of_le (by simp)) hx]
    _ = iteratedDeriv k (fun t => H (p,t)) 0 := (iteratedDeriv_transverse_eq_normed hH p k).symm
    _ = _ := Filter.EventuallyEq.iteratedDeriv_eq k hCurve

theorem lower_normal_reflection_eq_iteratedDeriv [FiniteDimensional ℝ P]
    (D : Set (P × ℝ)) (hD : IsOpen D) (f : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f D) (p : P) (hp : (p,(0 : ℝ))∈D) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun q : P × ℝ => f (q.1,-q.2))
      (lowerHalfSpace P) (p,0) (fun _ => (0,1))=
      (-1 : ℝ)^k • iteratedDeriv k (fun t => f (p,t)) 0 := by
  let R (q : P × ℝ) := (q.1,-q.2)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk contDiff_snd.neg
  have hOpen : IsOpen (R ⁻¹' D) := hD.preimage hR.continuous
  have hF : ContDiffOn ℝ ∞ (fun q => f (R q)) (R ⁻¹' D) :=
    hf.comp hR.contDiffOn (fun _ hx => hx)
  have hpR : (p,(0 : ℝ))∈R ⁻¹' D := by simpa only [mem_preimage,R,neg_zero] using hp
  calc
    _ = iteratedDeriv k (fun t => f (p,-t)) 0 :=
      lower_normal_within_eq_iteratedDeriv (R ⁻¹' D) hOpen (fun q => f (R q)) hF p hpR k
    _ = _ := by
      simpa only [neg_zero] using iteratedDeriv_comp_neg k (fun t => f (p,t)) (0 : ℝ)

end WeightedCalderon.InterfaceGluing
