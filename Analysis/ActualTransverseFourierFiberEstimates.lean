module
public import ActualTransverseFourierProductIntertwining
/-! The actual partial-transform fibers satisfy ALL four literal
one-dimensional bounds with the SAME coefficient constants, no Dk.
The SAME transformed original product operator is on each right-hand side.
Codex AI; accepted complex fiber estimates reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

theorem actualPartialAngularFourier_product_fiber_estimates
    (h : ℝ) (K : B → ℝ) (hK : ContDiff ℝ ∞ K)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤K x) (hupper : ∀ x,|K x|≤C)
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    let v := actualTransverseFourierFiberTest f hf hc ξ
    let F := actualTransverseFourierFiberTest (actualProductPositiveFamily h K f)
      (actualProductPositiveFamily_contDiff h K hK f hf)
      (actualProductPositiveFamily_hasCompactSupport h K f hc) ξ
    ((h^2*‖ξ‖^2)*κ*‖actualComplexTestToL2 v‖^2 ≤
        inner ℝ (actualComplexTestToL2 F) (actualComplexTestToL2 v) ∧
      inner ℝ (actualComplexTestToL2 F) (actualComplexTestToL2 v) ≤
        ‖actualComplexTestToL2 F‖*‖actualComplexTestToL2 v‖) ∧
    (h^2*‖ξ‖^2)*‖actualComplexTestToL2 v‖ ≤ κ⁻¹*‖actualComplexTestToL2 F‖ ∧
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative 0
      (actualComplexCoordinateTestDerivative 0 v))‖ ≤
        (1+C/κ)*‖actualComplexTestToL2 F‖ ∧
    (h^2*‖ξ‖^2)*‖actualComplexTestToL2
      (h • actualComplexCoordinateTestDerivative 0 v)‖^2 ≤
        κ⁻¹*‖actualComplexTestToL2 F‖^2 := by
  dsimp only
  rw [actualTransverseFourierFiberTest_product_operator]
  exact actualComplexOneDimensionalFourierFiber_estimates h (h^2*‖ξ‖^2)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) K hK κ C hκ hC hlower hupper
      (actualTransverseFourierFiberTest f hf hc ξ)

end WeightedCalderon.TransverseFourier
end
