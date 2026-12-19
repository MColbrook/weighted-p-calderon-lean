module

public import DistributionH1Representative

/-! Local actual H1 from value/derivative bounds on genuine enlarged tests.
The native distribution is restricted by Mathlib's actual continuous-linear
test inclusion; no restriction or H1 certificate is supplied.
Author: Codex AI. Reuse the proved native H1/Riesz construction,
the genuine enlargeNativeTest/monoCLM identity, and Mathlib test inclusion. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal Sobolev
open SobolevSpace.GraphSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_distribution_local_native_H1_of_enlarged_coordinate_test_bounds
    {n : ℕ} (O Ω : Opens (EuclideanSpace ℝ (Fin n))) (hOΩ : O ≤ Ω)
    (T : 𝓓'(Ω,ℝ)) (C₀ : ℝ≥0) (C : Fin n → ℝ≥0)
    (hT : ∀ φ : 𝓓(O,ℝ),
      ‖T (enlargeNativeTest hOΩ φ)‖ ≤
        (C₀ : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖)
    (hD : ∀ i (φ : 𝓓(O,ℝ)),
      ‖T (enlargeNativeTest hOΩ (nativeCoordinateTest i φ))‖ ≤
        (C i : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :
    ∃ W : WkpSpaceOn n 1 2 (O : Set (EuclideanSpace ℝ (Fin n))),
      ‖wkpBaseCoordinateCLM W‖ ≤ (C₀ : ℝ) ∧
      (∀ i, ‖wkpCoordinateCLM (singleDerivIndex n i) W‖ ≤ (C i : ℝ)) ∧
      T.comp (TestFunction.monoCLM ℝ :
        𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (O : Set (EuclideanSpace ℝ (Fin n)))) ⊤ := by
  let R : 𝓓'(O,ℝ) :=
    T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))
  have hr (φ : 𝓓(O,ℝ)) : R φ = T (enlargeNativeTest hOΩ φ) := by
    change T (TestFunction.monoCLM ℝ φ) = _
    rw [← enlargeNativeTest_eq_monoCLM hOΩ φ]
  obtain ⟨W,hw,hd,hrep⟩ :=
    exists_distribution_native_H1_of_coordinate_test_bounds O R C₀ C
      (by intro φ; rw [hr]; exact hT φ)
      (by intro i φ; rw [hr]; exact hD i φ)
  exact ⟨W,hw,hd,hrep⟩

end WeightedCalderon.DistributionRegularity
