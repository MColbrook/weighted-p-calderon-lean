module
public import ActualPhysicalScaledSobolevNonlinearity
public import NormalizedFluxRescaling
public import CompactTestL2
public import SobolevWeakDivergence
/-! Literal h^dimension pairing for the SAME native inverse-dilated
source class. Both source/test products are genuinely integrable.
This normalizes the actual original flux pairing to the physical
Sobolev remainder, without a desired source-identity certificate.
Codex AI; native dilation and Haar substitution reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_inverse_dilation_compact_source_pairing
    {n k : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
    (h : ℝ) (hh : 0<h) (F : WkpSpaceOn n k 2 univ) (phi : SmoothTest Ω) :
    let G := dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F
    Integrable (fun y => baseRepresentative G y*phi y) volume ∧
    Integrable (fun Y => baseRepresentative F Y*phi (h • Y)) volume ∧
    (∫ y,baseRepresentative G y*phi y)=
      h^n*∫ Y,baseRepresentative F Y*phi (h • Y) := by
  dsimp only
  let G := dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') F
  have hI0 := WeightedCalderon.Nonlinear.wholeHk_functionPairing_integrable G phi
  have hI1 := WeightedCalderon.Nonlinear.wholeHk_functionPairing_integrable
    F (fluxRescaledTest h hh.ne' phi)
  refine ⟨hI0,hI1,?_⟩
  have hBase := dilationWkpCLM_base_ae
    (by norm_num : (2:ℝ≥0∞)≠⊤) h⁻¹ (inv_ne_zero hh.ne') F
  simp only [SobolevSpace.domainMeasure,Measure.restrict_univ] at hBase
  let H : Space n→ℝ := fun y => baseRepresentative F (h⁻¹ • y)*phi y
  have hLeft : (∫ y,baseRepresentative G y*phi y)=∫ y,H y := by
    apply integral_congr_ae
    filter_upwards [hBase] with y hy
    rw [hy]
  have hComp : (fun Y => H (h • Y))=
      (fun Y => baseRepresentative F Y*phi (h • Y)) := by
    funext Y
    dsimp only [H]
    rw [smul_smul,inv_mul_cancel₀ hh.ne',one_smul]
  have hCV := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Space n)) H h (hR:=hh.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at hCV
  rw [hLeft,←hComp,hCV,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero n hh.ne'),one_mul]

end WeightedCalderon.CompactTest
end
