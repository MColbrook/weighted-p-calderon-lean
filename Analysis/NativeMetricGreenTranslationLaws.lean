module
public import NativeTranslationVolume
/-! Both full native Green point-source equations under a common physical
translation. Every compact product test, including diagonal tests, is retained.
Codex AI; reuses the attributed native Green symmetry/second law. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_translated_metric_green_first_law
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeTranslatedProductDistribution S T a
      (nativeFirstVariableMetricNegativeTestCLM hn (nativeTranslatedDomain S a)
        (nativeTranslatedDomain S a) (nativeTranslatedMetric g a)
        (smoothMetric_nativeTranslated hg a) Ψ) =
      ∫ x,Ψ (x,x)*chartVolume (nativeTranslatedMetric g a) x
        ∂volume.restrict (nativeTranslatedDomain S a : Set E) := by
  rw [nativeTranslatedProductDistribution_apply,
    native_product_translation_first_metric_test hn S g hg a,hT]
  simp_rw [nativeProductTranslationTestCLM_apply]
  exact (native_metric_diagonal_translation_integral S a g Ψ).symm

theorem native_translated_metric_green_second_law
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeTranslatedProductDistribution S T a
      (nativeSecondVariableMetricNegativeTest hn (nativeTranslatedDomain S a)
        (nativeTranslatedMetric g a) (smoothMetric_nativeTranslated hg a) Ψ) =
      ∫ x,Ψ (x,x)*chartVolume (nativeTranslatedMetric g a) x
        ∂volume.restrict (nativeTranslatedDomain S a : Set E) := by
  exact symmetric_native_metric_green_second_law hn (nativeTranslatedDomain S a)
    (nativeTranslatedMetric g a) (smoothMetric_nativeTranslated hg a)
    (nativeTranslatedProductDistribution S T a)
    (native_translated_metric_green_first_law hn S g hg T hT a)
    (nativeTranslatedProductDistribution_symmetry S T hSym a) Ψ

end WeightedCalderon.DistributionRegularity
end
