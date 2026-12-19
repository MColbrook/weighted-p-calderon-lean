module
public import PlanarLogResidualLimit
import Mathlib.Tactic

/-! Dominated convergence for the actual bounded coefficient residual against
a genuine compact smooth multiplier. The residual cap is explicit in this
generic analytic lemma; the normal-coordinate application derives it from the
constructed metric family. This leaf does not assert a point-source law.
New assembly: Codex AI; Mathlib/PDEAtlas Apache-2.0 reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory PotentialTheory.Planar
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem contDiff_planar_regularized_coefficient_residual
    (b : Fin 2 → Fin 2 → E → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (eps : ℝ) (heps : eps ≠ 0) :
    ContDiff ℝ ∞ (planarRegularizedCoefficientResidual b eps) := by
  unfold planarRegularizedCoefficientResidual
  apply ContDiff.neg
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  exact ((PDE.contDiff_top_partialDeriv (hb i j)).mul
    (PDE.contDiff_top_partialDeriv (contDiff_regularizedFundamentalSolution heps))).add
    ((hb i j).mul
      (PDE.contDiff_top_partialDeriv
        (PDE.contDiff_top_partialDeriv (contDiff_regularizedFundamentalSolution heps))))

theorem tendsto_integral_planar_regularized_coefficient_residual_inv_mul
    (b : Fin 2 → Fin 2 → E → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (g : E → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ eps : ℝ, eps ≠ 0 → ∀ x ∈ tsupport g,
      |planarRegularizedCoefficientResidual b eps x| ≤ C) :
    Tendsto (fun c : ℝ => ∫ x,
      planarRegularizedCoefficientResidual b c⁻¹ x * g x)
      atTop (𝓝 (∫ x,planarCoefficientResidual b x * g x)) := by
  have hmajor : Integrable (fun x => C * |g x|) :=
    (continuous_const.mul hg.abs).integrable_of_hasCompactSupport hc.abs.mul_left
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * |g x|) ?_ ?_ hmajor ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hcpos
    exact ((contDiff_planar_regularized_coefficient_residual b hb c⁻¹
      (inv_ne_zero hcpos.ne')).continuous.mul hg).aestronglyMeasurable
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hcpos
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport g
      · rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (hBound c⁻¹ (inv_ne_zero hcpos.ne') x hx) (abs_nonneg _)
      · have hz : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [hz,mul_zero,norm_zero,abs_zero,le_refl]
  · filter_upwards [Measure.ae_ne volume (0 : E)] with x hx
    exact (tendsto_planar_regularized_coefficient_residual_inv b hx).mul_const (g x)

end WeightedCalderon.DistributionRegularity
