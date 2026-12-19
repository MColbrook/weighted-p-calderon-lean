module
public import ScalarMatrixCompactSupport
public import PlanarLogResidualIntegral
import Mathlib.Tactic

/-! True planar logarithm variable-coefficient compact-test identity.
The compact-test IBP, exact regularized forcing and both genuine integral limits
derive the delta value and actual bounded residual. The test operator is the
transpose adjoint, so no coefficient symmetry is silently assumed. The
regularized residual cap is explicit in this generic lemma and must be derived
in the normal-metric caller. No Green/asymptotic certificate is used.
New assembly: Codex AI; PDEAtlas/Mathlib Apache-2.0 reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory PotentialTheory PotentialTheory.Planar
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planar_logarithm_matrix_compact_point_identity
    (b : Fin 2 → Fin 2 → E → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ eps : ℝ, eps ≠ 0 → ∀ x ∈ tsupport phi,
      |planarRegularizedCoefficientResidual b eps x| ≤ C) :
    (∫ x,fundamentalSolution 2 x *
      scalarMatrixNegativeDivergence
        (fun i j y => (if i = j then 1 else 0) + b j i y) phi x) =
      phi 0 + ∫ x,planarCoefficientResidual b x * phi x := by
  let a : Fin 2 → Fin 2 → E → ℝ := fun i j y => (if i = j then 1 else 0) + b i j y
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (a i j) := contDiff_const.add (hb i j)
  let aT : Fin 2 → Fin 2 → E → ℝ := fun i j => a j i
  have haT (i j : Fin 2) : ContDiff ℝ ∞ (aT i j) := ha j i
  have htest : ContDiff ℝ ∞ (scalarMatrixNegativeDivergence aT phi) :=
    contDiff_scalarMatrixNegativeDivergence aT haT phi hphi
  have htestc : HasCompactSupport (scalarMatrixNegativeDivergence aT phi) :=
    hasCompactSupport_scalarMatrixNegativeDivergence aT phi hc
  have hleft := tendsto_integral_regularizedFundamentalSolution_inv_mul htest.continuous htestc
  have hdelta := tendsto_integral_poleApproximation_inv
    (hphi.continuous.integrable_of_hasCompactSupport hc) hphi.continuous.continuousAt
  have hres := tendsto_integral_planar_regularized_coefficient_residual_inv_mul
    b hb phi hphi.continuous hc C hC hBound
  have hforcing (eps : ℝ) (heps : eps ≠ 0) (x : E) :
      scalarMatrixNegativeDivergence a (regularizedFundamentalSolution eps) x =
        poleApproximation eps x + planarRegularizedCoefficientResidual b eps x := by
    rw [scalarMatrixNegativeDivergence_eq_negative_row_divergence a ha
      (regularizedFundamentalSolution eps) (contDiff_regularizedFundamentalSolution heps) x]
    exact planar_regularized_matrix_forcing b eps heps x
      (fun i j => ((hb i j).differentiable (by simp)).differentiableAt)
  have hfamily :
      (fun c : ℝ => ∫ x,regularizedFundamentalSolution c⁻¹ x *
        scalarMatrixNegativeDivergence aT phi x) =ᶠ[atTop]
      (fun c : ℝ => (∫ x,poleApproximation c⁻¹ x * phi x) +
        ∫ x,planarRegularizedCoefficientResidual b c⁻¹ x * phi x) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hcpos
    have heps : c⁻¹ ≠ 0 := inv_ne_zero hcpos.ne'
    have hPoleCont : Continuous (poleApproximation c⁻¹) := by
      have hd : Continuous (fun x : E => Real.pi * (‖x‖ ^ 2 + c⁻¹ ^ 2) ^ 2) :=
        continuous_const.mul (((continuous_norm.pow 2).add continuous_const).pow 2)
      have hdpos (x : E) : 0 < Real.pi * (‖x‖ ^ 2 + c⁻¹ ^ 2) ^ 2 := by positivity
      unfold poleApproximation
      exact continuous_const.div hd (fun x => (hdpos x).ne')
    have hPoleInt : Integrable (fun x => poleApproximation c⁻¹ x * phi x) :=
      (hPoleCont.mul hphi.continuous).integrable_of_hasCompactSupport hc.mul_left
    have hResInt : Integrable (fun x => planarRegularizedCoefficientResidual b c⁻¹ x * phi x) :=
      ((contDiff_planar_regularized_coefficient_residual b hb c⁻¹ heps).continuous.mul
        hphi.continuous).integrable_of_hasCompactSupport hc.mul_left
    calc
      _ = ∫ x,phi x * scalarMatrixNegativeDivergence a (regularizedFundamentalSolution c⁻¹) x := by
        simpa only [aT] using
          scalarMatrixNegativeDivergence_compact_adjoint aT haT
            (regularizedFundamentalSolution c⁻¹) phi
            (contDiff_regularizedFundamentalSolution heps) hphi hc
      _ = ∫ x,phi x * (poleApproximation c⁻¹ x + planarRegularizedCoefficientResidual b c⁻¹ x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x =>
          congrArg (fun t : ℝ => phi x * t) (hforcing c⁻¹ heps x))
      _ = _ := by
        rw [← integral_add hPoleInt hResInt]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
  have heq := tendsto_nhds_unique hleft ((tendsto_congr' hfamily).mpr (hdelta.add hres))
  simpa only [aT,a,eq_comm] using heq

end WeightedCalderon.DistributionRegularity
