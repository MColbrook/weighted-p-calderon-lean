module
public import PlanarLogResidualLimit
import Mathlib.Tactic

/-! The actual limiting residual inherits the uniform regularized cap,
including at the pole. This does not identify the point mass with an L2 source.
New assembly: Codex AI; Mathlib closed-order limit calculus
and PDEAtlas Apache-2.0 flat-kernel definitions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter PotentialTheory.Planar
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planarCoefficientResidual_zero
    (b : Fin 2 → Fin 2 → E → ℝ) : planarCoefficientResidual b 0 = 0 := by
  simp only [planarCoefficientResidual,gradientKernel,hessianKernel]
  simp

theorem planarCoefficientResidual_bound_of_regularized
    (b : Fin 2 → Fin 2 → E → ℝ) (x : E) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ eps : ℝ, eps ≠ 0 → |planarRegularizedCoefficientResidual b eps x| ≤ C) :
    |planarCoefficientResidual b x| ≤ C := by
  by_cases hx : x = 0
  · simpa only [hx,planarCoefficientResidual_zero,abs_zero] using hC
  · apply le_of_tendsto (tendsto_planar_regularized_coefficient_residual_inv b hx).abs
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact hBound c⁻¹ (inv_ne_zero hc.ne')

end WeightedCalderon.DistributionRegularity
