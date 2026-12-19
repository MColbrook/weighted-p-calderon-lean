module

public import NativeMetricDilationTests
public import NativeDilationVolume

/-! BOTH original native Green point-source equations under positive dilation, for EVERY genuine compact product test including diagonal tests. The true test pullback, both operator intertwinings, native lambda^(-n-2) normalization and metric diagonal lambda^(-n) Jacobian are composed explicitly. No scalar/annular Green certificate or tensor-only law substitutes for the native equations. Codex AI, reusing attributed genuine native/metric and Mathlib volume calculus. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_dilated_metric_green_first_law
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (lam : ℝ) (hlam : 0 < lam)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeDilatedProductDistribution S T lam hlam.ne'
      (nativeFirstVariableMetricNegativeTestCLM hn (nativeDilatedDomain S lam)
        (nativeDilatedDomain S lam) (dilatedMetric g lam) (smoothMetric_dilated hg lam) Ψ) =
      ∫ x,Ψ (x,x)*chartVolume (dilatedMetric g lam) x
        ∂volume.restrict (nativeDilatedDomain S lam : Set E) := by
  have hcoef : (lam^(n+2))⁻¹ * lam^2 = (lam^n)⁻¹ := by
    rw [pow_add]
    field_simp [hlam.ne']
  rw [nativeDilatedProductDistribution_apply,
    native_product_dilation_first_metric_test hn S g hg lam hlam.ne']
  simp only [map_smul,smul_eq_mul]
  rw [hT,native_metric_diagonal_dilation_integral S lam hlam g Ψ]
  simp_rw [nativeProductDilationTestCLM_apply]
  rw [← mul_assoc,hcoef]

theorem native_dilated_metric_green_second_law
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (lam : ℝ) (hlam : 0 < lam)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeDilatedProductDistribution S T lam hlam.ne'
      (nativeSecondVariableMetricNegativeTest hn (nativeDilatedDomain S lam)
        (dilatedMetric g lam) (smoothMetric_dilated hg lam) Ψ) =
      ∫ x,Ψ (x,x)*chartVolume (dilatedMetric g lam) x
        ∂volume.restrict (nativeDilatedDomain S lam : Set E) := by
  exact symmetric_native_metric_green_second_law hn (nativeDilatedDomain S lam)
    (dilatedMetric g lam) (smoothMetric_dilated hg lam)
    (nativeDilatedProductDistribution S T lam hlam.ne')
    (native_dilated_metric_green_first_law hn S g hg T hT lam hlam)
    (nativeDilatedProductDistribution_symmetry S T hSym lam hlam.ne') Ψ

end WeightedCalderon.DistributionRegularity
end
