module
public import PlanarLogRegularizedJets
public import PlanarLogCoefficientResidual
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarHessian
import Mathlib.Tactic

/-! Actual off-pole limit of the regularized coefficient residual. The
normalization of the pinned Hessian kernel is retained explicitly: the
derivative of gradientKernel is hessianKernel/pi. No across-pole L1 assertion
or distributional point-source law follows from this leaf alone.
New assembly: Codex AI; PDEAtlas/Mathlib Apache-2.0 reuse. -/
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

def planarCoefficientResidual (b : Fin 2 → Fin 2 → E → ℝ) (x : E) : ℝ :=
  -(∑ i : Fin 2, ∑ j : Fin 2,
      (PDE.partialDeriv i (b i j) x * gradientKernel j x +
        b i j x * (hessianKernel i j x / Real.pi)))

theorem tendsto_planar_regularized_log_hessian_inv
    (i j : Fin 2) {x : E} (hx : x ≠ 0) :
    Tendsto (fun c : ℝ => PDE.partialDeriv i
      (PDE.partialDeriv j (regularizedFundamentalSolution c⁻¹)) x)
      atTop (𝓝 (hessianKernel i j x / Real.pi)) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hden : Tendsto (fun c : ℝ => ‖x‖ ^ 2 + c⁻¹ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    have hinv : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hc : Tendsto (fun _ : ℝ => ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := tendsto_const_nhds
    simpa using hc.add (hinv.pow 2)
  have hnum : Tendsto (fun c : ℝ =>
      -(1 / (2 * Real.pi)) *
        ((if i = j then 1 else 0) * (‖x‖ ^ 2 + c⁻¹ ^ 2) - 2 * x i * x j))
      atTop (𝓝 (-(1 / (2 * Real.pi)) *
        ((if i = j then 1 else 0) * ‖x‖ ^ 2 - 2 * x i * x j))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hden).sub tendsto_const_nhds)
  have hlim := hnum.div (hden.pow 2) (pow_ne_zero 2 (pow_ne_zero 2 hr))
  have heq : (fun c : ℝ => PDE.partialDeriv i
      (PDE.partialDeriv j (regularizedFundamentalSolution c⁻¹)) x) =ᶠ[atTop]
      (fun c : ℝ => -(1 / (2 * Real.pi)) *
        ((if i = j then 1 else 0) * (‖x‖ ^ 2 + c⁻¹ ^ 2) - 2 * x i * x j) /
          (‖x‖ ^ 2 + c⁻¹ ^ 2) ^ 2) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact planar_regularized_log_hessian c⁻¹ (inv_ne_zero hc.ne') i j x
  have hvalue : -(1 / (2 * Real.pi)) *
      ((if i = j then 1 else 0) * ‖x‖ ^ 2 - 2 * x i * x j) /
        (‖x‖ ^ 2) ^ 2 = hessianKernel i j x / Real.pi := by
    unfold hessianKernel
    split_ifs <;> field_simp [hr,Real.pi_ne_zero] <;> ring
  exact (tendsto_congr' heq).mpr (by simpa only [hvalue] using! hlim)

theorem tendsto_planar_regularized_coefficient_residual_inv
    (b : Fin 2 → Fin 2 → E → ℝ) {x : E} (hx : x ≠ 0) :
    Tendsto (fun c : ℝ => planarRegularizedCoefficientResidual b c⁻¹ x)
      atTop (𝓝 (planarCoefficientResidual b x)) := by
  unfold planarRegularizedCoefficientResidual planarCoefficientResidual
  apply Tendsto.neg
  apply tendsto_finset_sum
  intro i hi
  apply tendsto_finset_sum
  intro j hj
  exact ((tendsto_const_nhds.mul
      (tendsto_partialDeriv_regularizedFundamentalSolution_inv j hx)).add
    (tendsto_const_nhds.mul (tendsto_planar_regularized_log_hessian_inv i j hx)))

end WeightedCalderon.DistributionRegularity
