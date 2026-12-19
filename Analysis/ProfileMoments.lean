module

public import ProfileCell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact coefficient-forcing moments for the actual Wolff profile

The two diagonal and two cross moments in Colbrook's equation (3.20)
are evaluated over the actual phase period. The proof constructs explicit
antiderivatives composed with the genuine inverse phase and applies
Mathlib's fundamental theorem of calculus. Thus neither floating-point
quadrature nor a change-of-variables hypothesis is trusted.
-/

@[expose] public section

namespace WeightedCalderon.Profile

noncomputable section

@[simp] theorem chi_zero (p : ℝ) (hp : 1 < p) : chi p hp 0 = 0 := by
  simpa [phase] using chi_phase p hp 0

@[simp] theorem chi_profilePeriod (p : ℝ) (hp : 1 < p) :
    chi p hp (profilePeriod p) = -(2 * Real.pi) := by
  simpa [chi_zero] using chi_add_period p hp 0

theorem sin_two_neg_two_pi : Real.sin (2 * -(2 * Real.pi)) = 0 := by
  rw [Real.sin_two_mul]
  simp

theorem sin_four_neg_two_pi : Real.sin (4 * -(2 * Real.pi)) = 0 := by
  rw [show 4 * -(2 * Real.pi) = 2 * (2 * -(2 * Real.pi)) by ring,
    Real.sin_two_mul, sin_two_neg_two_pi]
  ring

theorem cos_two_neg_two_pi : Real.cos (2 * -(2 * Real.pi)) = 1 := by
  rw [Real.cos_two_mul]
  norm_num

theorem cos_four_neg_two_pi : Real.cos (4 * -(2 * Real.pi)) = 1 := by
  rw [show 4 * -(2 * Real.pi) = 2 * (2 * -(2 * Real.pi)) by ring,
    Real.cos_two_mul, cos_two_neg_two_pi]
  norm_num

def momentPrimitiveFirst (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -(((p + 2) * chi p hp s / 8 + Real.sin (2 * chi p hp s) / 4 +
    (2 - p) * Real.sin (4 * chi p hp s) / 32) / (p - 1))

def momentPrimitiveSecond (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -(((3 * p - 2) * chi p hp s / 8 - (p - 1) * Real.sin (2 * chi p hp s) / 4 +
    (p - 2) * Real.sin (4 * chi p hp s) / 32) / (p - 1))

def momentPrimitiveCross (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -((-p * Real.cos (2 * chi p hp s) / 8 +
    (p - 2) * Real.cos (4 * chi p hp s) / 32) / (p - 1))

theorem momentPrimitiveFirst_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (momentPrimitiveFirst p hp) (Real.cos (chi p hp s) ^ 2) s := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have hc := chi_hasDerivAt p hp s
  have hlin := (hc.const_mul (p + 2)).div_const 8
  have htwo := ((hc.const_mul 2).sin).div_const 4
  have hfour := (((hc.const_mul 4).sin).const_mul (2 - p)).div_const 32
  apply ((((hlin.add htwo).add hfour).div_const (p - 1)).neg).congr_deriv
  simp only [show 4 * chi p hp s = 2 * (2 * chi p hp s) by ring, Real.cos_two_mul]
  field_simp [hp0, hD0]
  unfold phaseDenominator
  have hs : Real.sin (chi p hp s) ^ 2 = 1 - Real.cos (chi p hp s) ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (chi p hp s)]
  rw [hs]
  ring

theorem momentPrimitiveSecond_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (momentPrimitiveSecond p hp) (Real.sin (chi p hp s) ^ 2) s := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have hc := chi_hasDerivAt p hp s
  have hlin := (hc.const_mul (3 * p - 2)).div_const 8
  have htwo := (((hc.const_mul 2).sin).const_mul (p - 1)).div_const 4
  have hfour := (((hc.const_mul 4).sin).const_mul (p - 2)).div_const 32
  apply ((((hlin.sub htwo).add hfour).div_const (p - 1)).neg).congr_deriv
  simp only [show 4 * chi p hp s = 2 * (2 * chi p hp s) by ring, Real.cos_two_mul]
  field_simp [hp0, hD0]
  unfold phaseDenominator
  have hs : Real.sin (chi p hp s) ^ 2 = 1 - Real.cos (chi p hp s) ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (chi p hp s)]
  rw [hs]
  ring

theorem momentPrimitiveCross_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (momentPrimitiveCross p hp)
      (Real.cos (chi p hp s) * Real.sin (chi p hp s)) s := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have hc := chi_hasDerivAt p hp s
  have htwo := (((hc.const_mul 2).cos).const_mul (-p)).div_const 8
  have hfour := (((hc.const_mul 4).cos).const_mul (p - 2)).div_const 32
  apply (((htwo.add hfour).div_const (p - 1)).neg).congr_deriv
  simp only [show 4 * chi p hp s = 2 * (2 * chi p hp s) by ring,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hp0, hD0]
  unfold phaseDenominator
  have hs : Real.sin (chi p hp s) ^ 2 = 1 - Real.cos (chi p hp s) ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (chi p hp s)]
  rw [hs]
  ring

/-- Exact first diagonal phase moment, evaluated by a genuine antiderivative. -/
theorem integral_cos_sq_chi (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, Real.cos (chi p hp s) ^ 2) =
      Real.pi * (p + 2) / (4 * (p - 1)) := by
  have hc : Continuous (fun s => Real.cos (chi p hp s) ^ 2) :=
    ((chi_contDiff p hp).cos.pow 2).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => momentPrimitiveFirst_hasDerivAt p hp s) (hc.intervalIntegrable _ _)]
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  simp only [momentPrimitiveFirst, chi_profilePeriod, chi_zero]
  rw [sin_two_neg_two_pi, sin_four_neg_two_pi]
  norm_num
  field_simp [hp0]
  ring

/-- Exact second diagonal phase moment. -/
theorem integral_sin_sq_chi (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, Real.sin (chi p hp s) ^ 2) =
      Real.pi * (3 * p - 2) / (4 * (p - 1)) := by
  have hc : Continuous (fun s => Real.sin (chi p hp s) ^ 2) :=
    ((chi_contDiff p hp).sin.pow 2).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => momentPrimitiveSecond_hasDerivAt p hp s) (hc.intervalIntegrable _ _)]
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  simp only [momentPrimitiveSecond, chi_profilePeriod, chi_zero]
  rw [sin_two_neg_two_pi, sin_four_neg_two_pi]
  norm_num
  field_simp [hp0]
  ring

/-- The cross moment vanishes exactly. -/
theorem integral_cos_sin_chi (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p,
      Real.cos (chi p hp s) * Real.sin (chi p hp s)) = 0 := by
  have hc : Continuous (fun s => Real.cos (chi p hp s) * Real.sin (chi p hp s)) :=
    ((chi_contDiff p hp).cos.mul (chi_contDiff p hp).sin).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => momentPrimitiveCross_hasDerivAt p hp s) (hc.intervalIntegrable _ _)]
  simp only [momentPrimitiveCross, chi_profilePeriod, chi_zero]
  rw [cos_two_neg_two_pi, cos_four_neg_two_pi]
  norm_num

theorem cellWeight_radius_flux_cancellation (p : ℝ) (hp : 1 < p) (s : ℝ) :
    phaseRadius p hp s ^ (-p) * phaseRadius p hp s * phaseRadius p hp s ^ (p - 1) = 1 := by
  have hr := phaseRadius_pos p hp s
  have hpow : phaseRadius p hp s ^ (p - 1) * phaseRadius p hp s = phaseRadius p hp s ^ p := by
    symm
    simpa only [show p - 1 + 1 = p by ring] using Real.rpow_add_one (ne_of_gt hr) (p - 1)
  calc
    _ = phaseRadius p hp s ^ (-p) *
        (phaseRadius p hp s ^ (p - 1) * phaseRadius p hp s) := by ring
    _ = phaseRadius p hp s ^ (-p) * phaseRadius p hp s ^ p := by rw [hpow]
    _ = 1 := by rw [← Real.rpow_add hr]; simp

theorem forcingMomentFirst_integrand (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * wave p hp s * profileFluxFirst p hp s = Real.cos (chi p hp s) ^ 2 := by
  calc
    _ = (phaseRadius p hp s ^ (-p) * phaseRadius p hp s * phaseRadius p hp s ^ (p - 1)) *
        Real.cos (chi p hp s) ^ 2 := by dsimp [cellWeight, wave, profileFluxFirst]; ring
    _ = _ := by rw [cellWeight_radius_flux_cancellation]; ring

theorem forcingMomentSecond_integrand (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * waveSlope p hp s * profileFluxSecond p hp s = Real.sin (chi p hp s) ^ 2 := by
  calc
    _ = (phaseRadius p hp s ^ (-p) * phaseRadius p hp s * phaseRadius p hp s ^ (p - 1)) *
        Real.sin (chi p hp s) ^ 2 := by dsimp [cellWeight, waveSlope, profileFluxSecond]; ring
    _ = _ := by rw [cellWeight_radius_flux_cancellation]; ring

theorem forcingMomentCross_integrand (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * wave p hp s * profileFluxSecond p hp s =
      Real.cos (chi p hp s) * Real.sin (chi p hp s) := by
  calc
    _ = (phaseRadius p hp s ^ (-p) * phaseRadius p hp s * phaseRadius p hp s ^ (p - 1)) *
        (Real.cos (chi p hp s) * Real.sin (chi p hp s)) := by
      dsimp [cellWeight, wave, profileFluxSecond]; ring
    _ = _ := by rw [cellWeight_radius_flux_cancellation]; ring

/-- The first forcing moment in source equation (3.20), with its full constant. -/
theorem forcing_moment_first (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * wave p hp s * profileFluxFirst p hp s) =
      Real.pi * (p + 2) / (4 * (p - 1)) := by
  simpa only [forcingMomentFirst_integrand] using integral_cos_sq_chi p hp

/-- The second forcing moment in source equation (3.20), with its full constant. -/
theorem forcing_moment_second (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * waveSlope p hp s * profileFluxSecond p hp s) =
      Real.pi * (3 * p - 2) / (4 * (p - 1)) := by
  simpa only [forcingMomentSecond_integrand] using integral_sin_sq_chi p hp

theorem forcing_moment_cross (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * wave p hp s * profileFluxSecond p hp s) = 0 := by
  simpa only [forcingMomentCross_integrand] using integral_cos_sin_chi p hp

theorem forcing_moment_cross_reverse (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * waveSlope p hp s * profileFluxFirst p hp s) = 0 := by
  have h : (fun s => cellWeight p hp s * waveSlope p hp s * profileFluxFirst p hp s) =
      (fun s => cellWeight p hp s * wave p hp s * profileFluxSecond p hp s) := by
    funext s
    dsimp [cellWeight, wave, waveSlope, profileFluxFirst, profileFluxSecond]
    ring
  rw [h]
  exact forcing_moment_cross p hp

end

end WeightedCalderon.Profile
