module
public import QuantitativeActualC2HolderLowerJets
import Mathlib.Tactic
/-! Bounded fixed-factor multiplication in the FULL actual C2,alpha norm.
The constant is chosen before every unknown C2 map and is linear in its
actual norm. All lower unknown jet Holder bounds are DERIVED from its full
norm; the unknown is not assumed C3. Codex AI.
Reuses the attributed Mathlib bilinear Leibniz/binomial jet proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_actual_C2_holder_fixed_bilinear_norm_bound
    (B : E →L[ℝ] F →L[ℝ] G) (g : X → F) (hg : ContDiff ℝ 2 g)
    (Mg Cg a : ℝ≥0) (ha : a ≤ 1)
    (hGCap : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j g x‖ ≤ (Mg : ℝ))
    (hGTop : ∀ j ≤ 2,HolderWith Cg a (iteratedFDeriv ℝ j g)) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundedC2Holder (E := X) (F := E) a,
      ∃ v : ActualBoundedC2Holder (E := X) (F := G) a,
        v.1=(fun x => B (f.1 x) (g x)) ∧
          actualC2HolderNorm v ≤ K*actualC2HolderNorm f := by
  classical
  let Q (j : ℕ) : ℝ≥0 := ∑ l ∈ Finset.range (j+1),(j.choose l : ℝ≥0)
  let T : ℝ≥0 := ∑ j : Fin 3,Q j
  let CN : ℝ≥0 := ‖B‖₊*T*Mg
  let CH : ℝ≥0 := ‖B‖₊*Q 2*(3*Mg+Cg)
  let D : ℝ≥0 := 1+CN+CH
  have hCN : CN ≤ D := by
    exact (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ≥0) from zero_le)).trans
      (le_add_of_nonneg_right (show 0 ≤ CH from zero_le))
  have hCH : CH ≤ D := le_add_of_nonneg_left (show 0 ≤ 1+CN from zero_le)
  refine ⟨4*(D : ℝ),by dsimp only [D];positivity,?_⟩
  intro f
  let M : ℝ≥0 := Real.toNNReal (actualC2HolderNorm f)
  have hM : (M : ℝ)=actualC2HolderNorm f :=
    Real.coe_toNNReal _ (actualC2HolderNorm_nonneg f)
  have hFCap : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j f.1 x‖ ≤ (M : ℝ) := by
    simpa only [hM] using actual_C2_holder_jet_bounds_of_norm f
  have hFH := actual_C2_holder_all_jet_bounds f.1 f.2.1 M a ha hFCap
    (actual_C2_holder_second_holder_of_norm f)
  have hvC : ContDiff ℝ 2 (fun x => B (f.1 x) (g x)) :=
    (B.contDiff.comp f.2.1).clm_apply hg
  have hvCap (j : ℕ) (hj : j ≤ 2) (x : X) :
      ‖iteratedFDeriv ℝ j (fun y => B (f.1 y) (g y)) x‖ ≤ ((M*D : ℝ≥0) : ℝ) := by
    have hb := actual_bilinear_jet_norm_bound j B f.1 g
      (f.2.1.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))
      x M Mg (fun l hl => hFCap l (hl.trans hj) x) (fun l hl => hGCap l (hl.trans hj) x)
    have hQ : Q j ≤ T := Finset.single_le_sum (f := fun q : Fin 3 => Q q) (fun _ _ => zero_le) (Finset.mem_univ (⟨j,by omega⟩ : Fin 3))
    have hCost : ‖B‖₊*Q j*M*Mg ≤ M*CN := by
      calc
        _=M*(‖B‖₊*Q j*Mg) := by ring
        _≤_ := by dsimp only [CN];gcongr
    have hD : M*CN ≤ M*D := mul_le_mul_of_nonneg_left hCN (show 0 ≤ M from zero_le)
    have hCD := hCost.trans hD
    dsimp only [Q] at hCD
    exact hb.trans (by exact_mod_cast hCD)
  have hvH := actual_finite_bilinear_top_jet_holder_of_all_jet_bounds
    2 B univ f.1 g f.2.1 hg (3*M) Cg M Mg a
      (fun j hj => (hFH j hj).holderOnWith univ)
      (fun j hj => (hGTop j hj).holderOnWith univ)
      (fun j hj x _ => hFCap j hj x) (fun j hj x _ => hGCap j hj x)
  have hCostH : ‖B‖₊*Q 2*((3*M)*Mg+M*Cg)=M*CH := by dsimp only [CH];ring
  change HolderOnWith (‖B‖₊*Q 2*((3*M)*Mg+M*Cg)) a
    (iteratedFDeriv ℝ 2 (fun x => B (f.1 x) (g x))) univ at hvH
  rw [hCostH] at hvH
  have hTop : HolderWith (M*D) a (iteratedFDeriv ℝ 2 (fun x => B (f.1 x) (g x))) :=
    holderOnWith_univ.mp (hvH.mono_const (mul_le_mul_of_nonneg_left hCH (show 0 ≤ M from zero_le)))
  let v : ActualBoundedC2Holder (E := X) (F := G) a :=
    ⟨(fun x => B (f.1 x) (g x)),hvC,
      fun j hj => ⟨(M*D : ℝ≥0),hvCap j hj⟩,hTop.memHolder⟩
  refine ⟨v,rfl,?_⟩
  have hv := actual_C2_holder_norm_le_of_bounds v (M*D) hvCap hTop
  simpa only [NNReal.coe_mul,hM,mul_assoc,mul_comm (actualC2HolderNorm f) (D : ℝ)] using hv

end WeightedCalderon.CriticalRegularity
