module

public import MetricProjectedMatrixForcing
public import NativeDensityNormalization

/-! True density normalization commutes with the ACTUAL two nested native test inclusions of the projected distribution. Exact same distribution and metric density, not a reading or operator certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions Sobolev
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem normalized_tensor_projection_nested_restriction
    (hn : 0 < n) (S Z Ω O : Opens E) (hOΩ : O ≤ Ω) (hΩS : Ω ≤ S)
    (T : 𝓓'(nativeProductDomain S Z,ℝ))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (f : 𝓓(Z,ℝ)) :
    (densityNormalizeDistribution hn S ρ hρ hρne (nativeTensorProjection S Z T f)).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      (restrictedMultipliedTensorProjection hn S Z Ω T (fun x => (ρ x)⁻¹)
        ((hρ.inv hρne).mono hΩS) f).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) := by
  ext φ
  change nativeTensorProjection S Z T f
    (localNativeTestMultiplier hn S (fun x => (ρ x)⁻¹) (hρ.inv hρne)
      (TestFunction.monoCLM ℝ φ)) =
    nativeTensorProjection S Z T f
      (TestFunction.monoCLM ℝ
        (localNativeTestMultiplier hn Ω (fun x => (ρ x)⁻¹) ((hρ.inv hρne).mono hΩS)
          (TestFunction.monoCLM ℝ φ)))
  congr 1
  rw [← enlargeNativeTest_eq_monoCLM (hOΩ.trans hΩS),
    ← enlargeNativeTest_eq_monoCLM hΩS,← enlargeNativeTest_eq_monoCLM hOΩ]
  ext x
  rfl

end WeightedCalderon.DistributionRegularity
end
