module

public import LocalizedInverseTested
public import ActualTransformedLinearOperator

/-! Domain extension preserves the literal forward differential expression.
This restricts the proved actual source-to-model identity to an inner target.
No coefficient estimate or PDE conclusion is added as an input. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {d n : ℕ} {Ω V : TopologicalSpace.Opens (Space d)}

set_option backward.isDefEq.respectTransparency false

private theorem derivative_coe_function (v : Space d) (φ : SmoothTest Ω) :
    (derivative v φ : Space d → ℝ) = fun x => fderiv ℝ (φ : Space d → ℝ) x v :=
  funext (derivative_apply v φ)

private theorem multiplier_coe_function (a : Space d → ℝ) (ha : ContDiff ℝ ∞ a)
    (φ : SmoothTest Ω) : (multiplier a ha φ : Space d → ℝ) = fun x => a x * φ x := rfl

set_option maxHeartbeats 1500000 in
theorem perturbedProductModel_coe_congr
    (p h : ℝ) (a b : Fin d) (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (q : SmoothTestCoefficients d) (φ : SmoothTest Ω) (ψ : SmoothTest V)
    (heq : (φ : Space d → ℝ) = (ψ : Space d → ℝ)) :
    (perturbedProductModel p h a b κ hκ q φ : Space d → ℝ) =
      (perturbedProductModel p h a b κ hκ q ψ : Space d → ℝ) := by
  rcases φ with ⟨f, hf, hfc, hfs⟩
  rcases ψ with ⟨g, hg, hgc, hgs⟩
  change f = g at heq
  subst g
  funext x
  simp [perturbedProductModel, productModelForward,
    SmoothTestCoefficients.operator, scaledSecondOrderTestOperator,
    transverseDiffusion, weightedSecond, fastMultiplier,
    coordinateTestDerivative_apply, derivative_apply, multiplier_apply,
    derivative_coe_function, multiplier_coe_function]

set_option maxHeartbeats 1500000 in
theorem actualTransformedLinearized_model_identity_restrict
    {Ω V : TopologicalSpace.Opens (Space (n + 2))}
    (hVΩ : (V : Set (Space (n + 2))) ⊆ (Ω : Set (Space (n + 2))))
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ) (c : Space (n + 2) → ℝ)
    (h : ℝ) (hh : h ≠ 0) (hs : |h| < C.radius) (q : SmoothTestCoefficients (n + 2))
    (hop : ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
      actualTransformedLinearizedScalar p hp ell theta C v M c h hh hs φ y =
        perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) q φ y) :
    ∀ φ : SmoothTest V, ∀ y ∈ V,
      actualTransformedLinearizedScalar p hp ell theta C v M c h hh hs φ y =
        perturbedProductModel p h 0 1 (flattenedModelCoefficient p)
          (flattenedModelCoefficient_contDiff p) q φ y := by
  intro φ y hy
  let φΩ : SmoothTest Ω := ⟨(φ : Space (n + 2) → ℝ), φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans hVΩ⟩
  exact (hop φΩ y (hVΩ hy)).trans (congrFun
    (perturbedProductModel_coe_congr p h 0 1 (flattenedModelCoefficient p)
      (flattenedModelCoefficient_contDiff p) q φΩ φ rfl) y)


end WeightedCalderon.Nonlinear
