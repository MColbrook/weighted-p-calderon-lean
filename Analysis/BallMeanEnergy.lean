module

public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Ball
public import Mathlib.MeasureTheory.Function.L2Space

/-! The proved actual ball mean-Poincare inequality in the literal squared
energy form used for the weighted anchored restriction. The input is an
actual H1 graph on the ball, not a supplied Poincare certificate. The single
constant is independent of the center, radius and function.
Attribution: pinned PDEAtlas actual ball theorem, Apache-2.0; Mathlib's L2
inner-product integral identity. New conversion: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.AnchoredBall

open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} [Fact (0 < n)]

 theorem exists_ball_mean_energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ^n) (r : ℝ), 0 < r →
      ∀ U : H¹(ball x r),
        (∫ y in ball x r,
          (wkpBaseCoordinateCLM U y -
            ⨍ z, wkpBaseCoordinateCLM U z ∂SobolevSpace.domainMeasure n (ball x r)) ^ 2) ≤
          (C * r) ^ 2 * ‖wkpGradientCLM U‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_poincare_mean_ball (n := n) (p := (2 : ENNReal))
  refine ⟨C, hC, fun x r hr U => ?_⟩
  let μ := SobolevSpace.domainMeasure n (ball x r)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (ball x r)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let f : ℝ^n → ℝ := fun y => wkpBaseCoordinateCLM U y - ⨍ z, wkpBaseCoordinateCLM U z ∂μ
  have hF : MemLp f 2 μ :=
    (Lp.memLp (wkpBaseCoordinateCLM (subtractMean U))).ae_eq (subtractMean_base_ae U)
  let F : Lp ℝ 2 μ := hF.toLp f
  have hnorm : ‖F‖ = (eLpNorm f 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hF.coeFn_toLp]
  have henergy : (∫ y, (f y) ^ 2 ∂μ) = ‖F‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hp := hP x r hr U
  change (eLpNorm f 2 μ).toReal ≤ C * r * ‖wkpGradientCLM U‖ at hp
  have hsq : (eLpNorm f 2 μ).toReal ^ 2 ≤ (C * r) ^ 2 * ‖wkpGradientCLM U‖ ^ 2 := by
    have hb := (sq_le_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC.le hr.le) (norm_nonneg _))).mpr hp
    simpa only [mul_pow] using hb
  change (∫ y, (f y) ^ 2 ∂μ) ≤ _
  rw [henergy, hnorm]
  exact hsq

end WeightedCalderon.AnchoredBall

end
