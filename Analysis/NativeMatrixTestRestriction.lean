module

public import NativeMatrixTestPairing

/-! Actual matrix test operators commute with genuine native test inclusion.
Thus the native homogeneous distribution law restricts to any smaller open set.
AI-author Codex AI; Mathlib's native test inclusion is reused. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem matrixTestOperator_enlarge
    (O Ω : Opens E) (h : O ≤ Ω)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (φ : 𝓓(O,ℝ)) :
    matrixTestOperator a ha Ω (enlargeNativeTest h φ) =
      enlargeNativeTest h (matrixTestOperator a ha O φ) := by
  ext x
  rfl

theorem harmonic_distribution_restrict
    (O Ω : Opens E) (h : O ≤ Ω)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (T : 𝓓'(Ω,ℝ))
    (hT : ∀ φ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω φ) = 0) :
    ∀ φ : 𝓓(O,ℝ),
      (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)))
        (matrixTestOperator a ha O φ) = 0 := by
  intro φ
  change T (TestFunction.monoCLM ℝ (matrixTestOperator a ha O φ)) = 0
  rw [← enlargeNativeTest_eq_monoCLM h,← matrixTestOperator_enlarge O Ω h a ha φ]
  exact hT (enlargeNativeTest h φ)


end WeightedCalderon.DistributionRegularity
end
