module

public import CappedMomentRecurrence
public import GradientMoserPowers

/-!
# Actual gradient moment controlled by the normalized relative power

The high-gradient constitutive comparison gives the exact exponent
r+2*min(1,p/2), and the region below unit gradient contributes only one.
The true integral moment and its integrability are constructed from the
actual normalized relative size, with constants independent of epsilon/L.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem gradient_rpow_le_normalized_relative_size (p ε L r : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hr : 0 ≤ r) (a : E) :
    ‖a‖ ^ (r + 2 * cappedIterationBaseExponent p) ≤ 1 +
      ((2 : ℝ) ^ ((r + 2 * cappedIterationBaseExponent p) / 2) / cappedIterationLowerConstant p) *
        normalizedCappedPowerSize p ε L r a := by
  let β := cappedIterationBaseExponent p
  let P := r + 2 * β
  let σ := (1 + ‖a‖ ^ 2) / 2
  let c := cappedIterationLowerConstant p
  have hβ : 0 < β := cappedIterationBaseExponent_pos p hp
  have hP : 0 < P := by dsimp [P]; linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hc : 0 < c := cappedIterationLowerConstant_pos p
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hR := normalizedCappedPowerSize_nonneg p ε L r hε hLp a
  have hK : 0 ≤ (2 : ℝ) ^ (P / 2) / c := by positivity
  change ‖a‖ ^ P ≤ 1 + ((2 : ℝ) ^ (P / 2) / c) * normalizedCappedPowerSize p ε L r a
  by_cases ha : 1 ≤ ‖a‖ ^ 2
  · have hsize := mul_le_mul_of_nonneg_right
      (capped_relative_size_high_lower p ε L hp hε hε1 hL a ha)
      (Real.rpow_nonneg hσ.le (r / 2))
    have he : β + r / 2 = P / 2 := by dsimp [P]; ring
    have hsize' : c * σ ^ (P / 2) ≤ normalizedCappedPowerSize p ε L r a := by
      calc
        c * σ ^ (P / 2) = (c * σ ^ β) * σ ^ (r / 2) := by rw [← he, Real.rpow_add hσ]; ring
        _ ≤ _ := hsize
    have hpow : (‖a‖ ^ 2) ^ (P / 2) ≤ (2 * σ) ^ (P / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) (by dsimp [σ]; nlinarith) (by linarith)
    have heNorm : (‖a‖ ^ 2) ^ (P / 2) = ‖a‖ ^ P := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    rw [heNorm, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hσ.le] at hpow
    have hh := mul_le_mul_of_nonneg_left hsize' hK
    have hcancel : ((2 : ℝ) ^ (P / 2) / c) * (c * σ ^ (P / 2)) =
        (2 : ℝ) ^ (P / 2) * σ ^ (P / 2) := by field_simp [hc.ne']
    rw [hcancel] at hh
    linarith
  · have ha' : ‖a‖ ≤ 1 := by
      have hh : ‖a‖ ^ 2 ≤ 1 := le_of_not_ge ha
      nlinarith [norm_nonneg a]
    have hh := Real.rpow_le_one (norm_nonneg _) ha' hP.le
    have hl := mul_nonneg hK hR
    linarith

theorem integrable_gradient_moment_of_relative_size [IsFiniteMeasure μ]
    (p ε L r : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hr : 0 ≤ r)
    {G : α → E} (hG : AEStronglyMeasurable G μ)
    (hsize : Integrable (fun x => normalizedCappedPowerSize p ε L r (G x)) μ) :
    Integrable (fun x => ‖G x‖ ^ (r + 2 * cappedIterationBaseExponent p)) μ ∧
      (∫ x, ‖G x‖ ^ (r + 2 * cappedIterationBaseExponent p) ∂μ) ≤ μ.real univ +
        ((2 : ℝ) ^ ((r + 2 * cappedIterationBaseExponent p) / 2) / cappedIterationLowerConstant p) *
          (∫ x, normalizedCappedPowerSize p ε L r (G x) ∂μ) := by
  let K := (2 : ℝ) ^ ((r + 2 * cappedIterationBaseExponent p) / 2) / cappedIterationLowerConstant p
  have hi := (integrable_const (1 : ℝ)).add (hsize.const_mul K)
  have hP0 : 0 ≤ r + 2 * cappedIterationBaseExponent p := by
    have hb := cappedIterationBaseExponent_pos p hp
    linarith
  have hcont : Continuous (fun a : E => ‖a‖ ^ (r + 2 * cappedIterationBaseExponent p)) :=
    continuous_norm.rpow_const (fun _ => Or.inr hP0)
  have hAS := hcont.comp_aestronglyMeasurable hG
  have hd (x) := gradient_rpow_le_normalized_relative_size p ε L r hp hε hε1 hL hr (G x)
  have hm : Integrable (fun x => ‖G x‖ ^ (r + 2 * cappedIterationBaseExponent p)) μ := by
    apply hi.mono' hAS
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hd x
  refine ⟨hm, ?_⟩
  have hh := integral_mono_ae hm hi (Eventually.of_forall hd)
  simpa only [Pi.add_apply, integral_add (integrable_const _) (hsize.const_mul K),
    integral_const, smul_eq_mul, mul_one, integral_const_mul, K] using! hh

theorem tendsto_gradient_moser_moment_exponent (p χ : ℝ) (hp : 1 < p) (hχ : 1 < χ) :
    Tendsto (fun j => gradientMoserPower p χ j + 2 * cappedIterationBaseExponent p) atTop atTop := by
  have hβ := cappedIterationBaseExponent_pos p hp
  simp only [gradientMoserPower_add_base]
  exact (tendsto_pow_atTop_atTop_of_one_lt hχ).const_mul_atTop (by positivity)


end WeightedCalderon.CriticalRegularity
