module

public import CappedGradientCaccioppoliPointwise

/-!
# Integrability of actual capped gradient-power energies

Every power test has a finite auxiliary cap. Its weight is genuinely
bounded; the true H2 weak Hessian rows are L2 and the prescribed cutoff
and its gradient have constructed global bounds. These facts prove all
integrability needed by the Caccioppoli argument. No estimate or bound on
the unknown is supplied. The integrability witnesses may depend on the
test cap; the forthcoming energy inequality keeps that weight inside its
integrals.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem capped_test_power_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r τ : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : E => cappedGradientBase 1 τ a ^ (r / 2)) := by
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun a : E => ‖a‖ ^ 2) := contDiff_norm_sq ℝ
  have hB : ContDiff ℝ (⊤ : ℕ∞) (cappedGradientBase 1 τ : E → ℝ) :=
    contDiff_const.add ((contDiff_const.mul hS).div (contDiff_const.add hS)
      (fun a => (add_pos_of_pos_of_nonneg hτ (sq_nonneg ‖a‖)).ne'))
  exact hB.rpow_const_of_ne (fun a => (cappedGradientBase_pos 1 τ (by norm_num) hτ a).ne')

theorem capped_test_power_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) (a : E) :
    0 ≤ cappedGradientBase 1 τ a ^ (r / 2) ∧
      cappedGradientBase 1 τ a ^ (r / 2) ≤ (1 + τ) ^ (r / 2) := by
  have hbase := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  exact ⟨(Real.rpow_pos_of_pos hbase _).le,
    Real.rpow_le_rpow hbase.le (cappedGradientBase_bounds 1 τ hτ a).2 (by positivity)⟩

theorem weakSecondEnergy_integrable {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 V) : Integrable (weakSecondEnergy W) (domainMeasure n V) := by
  apply integrable_finsetSum
  intro k _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp (wkpGradientCLM (partialDerivCLM k W))).integrable_norm_rpow
      (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)

theorem actual_capped_caccioppoli_terms_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (D1 D2 : ℝ) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (W : WkpSpaceOn n 2 2 V) :
    Integrable (fun x => (η x) ^ 2 * cappedGradientTestWeight r τ W x * weakSecondEnergy W x)
      (domainMeasure n V) ∧
      Integrable (cappedCaccioppoliCost p ε L r τ D1 D2 η W) (domainMeasure n V) := by
  obtain ⟨B0, B1, hB0, hB1, hbound⟩ := smooth_compact_scalar_and_gradient_bounds η hη hηc
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  let α := cappedGradientTestWeight r τ W
  let Aτ : ℝ := (1 + τ) ^ (r / 2)
  let θ := cappedLowerConstant p 1 ε L
  let Λ : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  let Kf := (Λ * D1) ^ 2 / θ + Λ * D2
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  have hAτ : 0 ≤ Aτ := (Real.rpow_pos_of_pos (by linarith : 0 < 1 + τ) _).le
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hα (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ α x ∧ α x ≤ Aτ :=
    capped_test_power_bounds r τ hr hτ (Q x)
  have hαm : AEStronglyMeasurable α (domainMeasure n V) :=
    (capped_test_power_contDiff r τ hτ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Q)
  have hηm : AEStronglyMeasurable η (domainMeasure n V) := hη.continuous.aestronglyMeasurable
  have hgηm : AEStronglyMeasurable (gradient η) (domainMeasure n V) :=
    (PDE.Analysis.contDiff_top_gradient hη).continuous.aestronglyMeasurable
  have hS := weakSecondEnergy_integrable W
  have hSq : Integrable (fun x => ‖Q x‖ ^ 2) (domainMeasure n V) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp Q).integrable_norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hηsq (x : EuclideanSpace ℝ (Fin n)) : (η x) ^ 2 ≤ B0 ^ 2 := by
    nlinarith [(hbound x).1, abs_le.mp ((hbound x).1)]
  have hSi (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weakSecondEnergy W x :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  constructor
  · apply (hS.const_mul (B0 ^ 2 * Aτ)).mono'
      (((hηm.pow 2).mul hαm).mul hS.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      have hαx := (hα x).1
      have hSx := hSi x
      change ‖(η x) ^ 2 * α x * weakSecondEnergy W x‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (η x) ^ 2 * α x * weakSecondEnergy W x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hηsq x) (hα x).2 (hα x).1 (sq_nonneg B0)) (hSi x)
  · let C0 := Aτ * (B0 ^ 2 * Kf + (2 * Λ * B1) ^ 2 / θ)
    have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
    have hcostm : AEStronglyMeasurable (cappedCaccioppoliCost p ε L r τ D1 D2 η W) (domainMeasure n V) := by
      exact (hαm.mul hSq.aestronglyMeasurable).mul
        (((hηm.pow 2).mul_const Kf).add (((hgηm.norm.const_mul (2 * Λ)).pow 2).mul_const θ⁻¹))
    apply (hSq.const_mul C0).mono' hcostm
    exact Eventually.of_forall fun x => by
      have hαx := (hα x).1
      have hc0 : 0 ≤ cappedCaccioppoliCost p ε L r τ D1 D2 η W x := by
        change 0 ≤ α x * ‖Q x‖ ^ 2 * ((η x) ^ 2 * Kf + (2 * Λ * ‖gradient η x‖) ^ 2 / θ)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hc0]
      change α x * ‖Q x‖ ^ 2 * ((η x) ^ 2 * Kf + (2 * Λ * ‖gradient η x‖) ^ 2 / θ) ≤ C0 * ‖Q x‖ ^ 2
      calc
        _ ≤ Aτ * ‖Q x‖ ^ 2 * (B0 ^ 2 * Kf + (2 * Λ * B1) ^ 2 / θ) := by
          have hgbase : 2 * Λ * ‖gradient η x‖ ≤ 2 * Λ * B1 :=
            mul_le_mul_of_nonneg_left (hbound x).2 (by positivity)
          have hgsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Λ * ‖gradient η x‖) hgbase 2
          have hgdiv := div_le_div_of_nonneg_right hgsq hθ.le
          have hcoeff := add_le_add (mul_le_mul_of_nonneg_right (hηsq x) hKf) hgdiv
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hα x).2 (sq_nonneg _)) hcoeff
            (by positivity) (mul_nonneg hAτ (sq_nonneg _))
        _ = _ := by dsimp [C0]; ring


end WeightedCalderon.CriticalRegularity
