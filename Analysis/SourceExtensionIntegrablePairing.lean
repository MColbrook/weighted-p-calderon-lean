module
public import SupportedL2Source

/-! Actual integrability survives the genuine supported L2 source
extension. This strengthens the earlier exact pairing identity by
retaining the original-source integrability needed for a kernel row.
Codex AI; attributed sourceExtension_ae/pairing
and pinned indicator/restricted-measure integration proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem sourceExtension_integrable_pairing
    (Ω J : Set (Space n)) (hJ : MeasurableSet J) (hJΩ : J⊆Ω)
    (F : DerivLp n 2 J) (k : Space n → ℝ)
    (hint : Integrable (fun x => sourceExtension Ω J hJ F x*k x)
      (SobolevSpace.domainMeasure n Ω)) :
    Integrable (fun x => F x*k x) (SobolevSpace.domainMeasure n J) ∧
      (∫ x,sourceExtension Ω J hJ F x*k x ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x,F x*k x ∂SobolevSpace.domainMeasure n J := by
  have hAE :
      (fun x => sourceExtension Ω J hJ F x*k x)
        =ᵐ[SobolevSpace.domainMeasure n Ω]
      J.indicator (fun x => F x*k x) := by
    filter_upwards [sourceExtension_ae Ω J hJ F] with x hx
    rw [hx]
    by_cases hxJ : x∈J <;> simp [Set.indicator,hxJ]
  have hi := (integrable_indicator_iff hJ).mp (hint.congr hAE)
  refine ⟨?_,sourceExtension_pairing Ω J hJ hJΩ F k⟩
  simpa only [IntegrableOn,SobolevSpace.domainMeasure,
    Measure.restrict_restrict hJ,inter_eq_left.mpr hJΩ] using hi

end WeightedCalderon.PhysicalExterior
