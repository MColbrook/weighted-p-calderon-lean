module

public import ProfileMoments
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Transport moments of the actual periodic Wolff cell

This verifies the exact transport coefficients in Colbrook's equations
(3.17)--(3.19). All profiles, coefficients, derivatives and integrals are
the actual functions constructed in the preceding modules.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

theorem integral_from_smooth_primitive (P f : ℝ → ℝ) (T : ℝ)
    (hP : ContDiff ℝ ∞ P) (hd : ∀ s, HasDerivAt P (f s) s) :
    (∫ s in (0 : ℝ)..T, f s) = P T - P 0 := by
  have heq : deriv P = f := funext (fun s => (hd s).deriv)
  have hint : IntervalIntegrable f MeasureTheory.volume 0 T := by
    rw [← heq]
    exact (hP.continuous_deriv (by simp)).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint

def framePrimitiveCos (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -(chi p hp s / 2 + Real.sin (2 * chi p hp s) / 4)

def framePrimitiveSin (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -(chi p hp s / 2 - Real.sin (2 * chi p hp s) / 4)

def framePrimitiveCross (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  -(Real.sin (chi p hp s) ^ 2 / 2)

theorem framePrimitiveCos_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (framePrimitiveCos p hp)
      ((p - 1) * Real.cos (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s)) s := by
  have hc := chi_hasDerivAt p hp s
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  apply (((hc.div_const 2).add (((hc.const_mul 2).sin).div_const 4)).neg).congr_deriv
  rw [Real.cos_two_mul]
  field_simp [hD0]
  ring

theorem framePrimitiveSin_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (framePrimitiveSin p hp)
      ((p - 1) * Real.sin (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s)) s := by
  have hc := chi_hasDerivAt p hp s
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  apply (((hc.div_const 2).sub (((hc.const_mul 2).sin).div_const 4)).neg).congr_deriv
  rw [Real.cos_two_mul_eq_one_sub]
  field_simp [hD0]
  ring

theorem framePrimitiveCross_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (framePrimitiveCross p hp)
      ((p - 1) * Real.cos (chi p hp s) * Real.sin (chi p hp s) /
        phaseDenominator p (chi p hp s)) s := by
  have hc := chi_hasDerivAt p hp s
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  apply ((((hc.sin).pow 2).div_const 2).neg).congr_deriv
  field_simp [hD0]
  ring

theorem integral_frame_cos (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p,
      (p - 1) * Real.cos (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s)) = Real.pi := by
  have hP : ContDiff ℝ ∞ (framePrimitiveCos p hp) := by
    have hc := chi_contDiff p hp
    unfold framePrimitiveCos
    fun_prop
  rw [integral_from_smooth_primitive _ _ _ hP (framePrimitiveCos_hasDerivAt p hp)]
  simp only [framePrimitiveCos, chi_zero, chi_profilePeriod]
  rw [sin_two_neg_two_pi]
  norm_num
  ring

theorem integral_frame_sin (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p,
      (p - 1) * Real.sin (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s)) = Real.pi := by
  have hP : ContDiff ℝ ∞ (framePrimitiveSin p hp) := by
    have hc := chi_contDiff p hp
    unfold framePrimitiveSin
    fun_prop
  rw [integral_from_smooth_primitive _ _ _ hP (framePrimitiveSin_hasDerivAt p hp)]
  simp only [framePrimitiveSin, chi_zero, chi_profilePeriod]
  rw [sin_two_neg_two_pi]
  norm_num
  ring

theorem integral_frame_cross (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p,
      (p - 1) * Real.cos (chi p hp s) * Real.sin (chi p hp s) /
        phaseDenominator p (chi p hp s)) = 0 := by
  have hP : ContDiff ℝ ∞ (framePrimitiveCross p hp) := by
    have hc := chi_contDiff p hp
    unfold framePrimitiveCross
    fun_prop
  rw [integral_from_smooth_primitive _ _ _ hP (framePrimitiveCross_hasDerivAt p hp)]
  simp [framePrimitiveCross]

theorem integral_cell_ratio (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellB12 p hp s / cellB22 p hp s) = 0 := by
  have hP : ContDiff ℝ ∞ (fun s => -Real.log (phaseRadius p hp s)) :=
    ((phaseRadius_contDiff p hp).log (fun s => ne_of_gt (phaseRadius_pos p hp s))).neg
  have hd : ∀ s, HasDerivAt (fun t => -Real.log (phaseRadius p hp t))
      (cellB12 p hp s / cellB22 p hp s) s := by
    intro s
    apply ((log_phaseRadius_hasDerivAt p hp s).neg).congr_deriv
    rw [cellB12_div_cellB22]
    ring
  rw [integral_from_smooth_primitive _ _ _ hP hd]
  have hR : phaseRadius p hp (profilePeriod p) = phaseRadius p hp 0 := by
    simpa only [zero_add] using phaseRadius_periodic p hp 0
  rw [hR]
  ring

def transportAction (p : ℝ) (a b v : ℝ → ℝ) (s : ℝ) : ℝ :=
  p * a s * v s + 2 * b s * deriv v s + deriv b s * v s

def transportMoment (p : ℝ) (hp : 1 < p) (a b φ ψ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * φ s * transportAction p a b ψ s

theorem transportAction_contDiff (p : ℝ) (a b v : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (transportAction p a b v) := by
  have hb' := (contDiff_infty_iff_deriv.mp hb).2
  have hv' := (contDiff_infty_iff_deriv.mp hv).2
  unfold transportAction
  fun_prop

theorem transport_symmetry_identity (p : ℝ) (hp : 1 < p) (a b φ ψ : ℝ → ℝ) (s : ℝ)
    (hb : DifferentiableAt ℝ b s) (hφ : DifferentiableAt ℝ φ s) (hψ : DifferentiableAt ℝ ψ s) :
    cellWeight p hp s * φ s * transportAction p a b ψ s +
      cellWeight p hp s * ψ s * transportAction p a b φ s =
      2 * deriv (fun t => cellWeight p hp t * b t * φ t * ψ t) s +
      2 * p * cellWeight p hp s *
        (a s - cellB12 p hp s / cellB22 p hp s * b s) * φ s * ψ s := by
  have hd : HasDerivAt (fun t => cellWeight p hp t * b t * φ t * ψ t)
      (((cellWeight p hp s * p * (cellB12 p hp s / cellB22 p hp s) * b s +
          cellWeight p hp s * deriv b s) * φ s +
          cellWeight p hp s * b s * deriv φ s) * ψ s +
          cellWeight p hp s * b s * φ s * deriv ψ s) s := by
    convert! (((cellWeight_hasDerivAt p hp s).mul hb.hasDerivAt).mul hφ.hasDerivAt).mul
      hψ.hasDerivAt using 1
  rw [hd.deriv]
  unfold transportAction
  ring

theorem transportMoment_symmetry (p : ℝ) (hp : 1 < p) (a b φ ψ : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hbT : Function.Periodic b (profilePeriod p))
    (hφT : Function.Periodic φ (profilePeriod p))
    (hψT : Function.Periodic ψ (profilePeriod p)) :
    transportMoment p hp a b φ ψ + transportMoment p hp a b ψ φ =
      2 * p * (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s *
        (a s - cellB12 p hp s / cellB22 p hp s * b s) * φ s * ψ s) := by
  let Q : ℝ → ℝ := fun s => cellWeight p hp s * b s * φ s * ψ s
  let H : ℝ → ℝ := fun s => cellWeight p hp s *
    (a s - cellB12 p hp s / cellB22 p hp s * b s) * φ s * ψ s
  have hQ : ContDiff ℝ ∞ Q := (((cellWeight_contDiff p hp).mul hb).mul hφ).mul hψ
  have hratio : ContDiff ℝ ∞ (fun s => cellB12 p hp s / cellB22 p hp s) :=
    (cellB12_contDiff p hp).div (cellB22_contDiff p hp) (fun s => ne_of_gt (cellB22_pos p hp s))
  have hH : ContDiff ℝ ∞ H :=
    (((cellWeight_contDiff p hp).mul (ha.sub (hratio.mul hb))).mul hφ).mul hψ
  have hF := ((cellWeight_contDiff p hp).mul hφ).mul (transportAction_contDiff p a b ψ ha hb hψ)
  have hG := ((cellWeight_contDiff p hp).mul hψ).mul (transportAction_contDiff p a b φ ha hb hφ)
  have hQint : (∫ s in (0 : ℝ)..profilePeriod p, deriv Q s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((hQ.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt)
      ((hQ.continuous_deriv (by simp)).intervalIntegrable _ _)]
    have hq : Q (profilePeriod p) = Q 0 := by
      have hm := cellWeight_periodic p hp 0
      have hb0 := hbT 0
      have hφ0 := hφT 0
      have hψ0 := hψT 0
      simp only [zero_add] at hm hb0 hφ0 hψ0
      dsimp [Q]
      rw [hm, hb0, hφ0, hψ0]
    rw [hq]
    ring
  unfold transportMoment
  rw [← intervalIntegral.integral_add (hF.continuous.intervalIntegrable _ _)
    (hG.continuous.intervalIntegrable _ _)]
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p, 2 * deriv Q s + (2 * p) * H s := by
      apply intervalIntegral.integral_congr
      intro s hs
      convert! transport_symmetry_identity p hp a b φ ψ s
        ((hb.differentiable (by simp)).differentiableAt)
        ((hφ.differentiable (by simp)).differentiableAt)
        ((hψ.differentiable (by simp)).differentiableAt) using 1
      dsimp [Q, H]
      ring
    _ = (∫ s in (0 : ℝ)..profilePeriod p, 2 * deriv Q s) +
        ∫ s in (0 : ℝ)..profilePeriod p, (2 * p) * H s := by
      exact intervalIntegral.integral_add
        ((continuous_const.mul (hQ.continuous_deriv (by simp))).intervalIntegrable _ _)
        ((continuous_const.mul hH.continuous).intervalIntegrable _ _)
    _ = 2 * (∫ s in (0 : ℝ)..profilePeriod p, deriv Q s) +
        (2 * p) * ∫ s in (0 : ℝ)..profilePeriod p, H s := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by rw [hQint]; ring

theorem transportMoment_skew (p : ℝ) (hp : 1 < p) (a b φ ψ : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    transportMoment p hp a b φ ψ - transportMoment p hp a b ψ φ =
      2 * (∫ s in (0 : ℝ)..profilePeriod p,
        cellWeight p hp s * b s * (φ s * deriv ψ s - deriv φ s * ψ s)) := by
  have hF := ((cellWeight_contDiff p hp).mul hφ).mul (transportAction_contDiff p a b ψ ha hb hψ)
  have hG := ((cellWeight_contDiff p hp).mul hψ).mul (transportAction_contDiff p a b φ ha hb hφ)
  unfold transportMoment
  rw [← intervalIntegral.integral_sub (hF.continuous.intervalIntegrable _ _)
    (hG.continuous.intervalIntegrable _ _)]
  calc
    _ = ∫ s in (0 : ℝ)..profilePeriod p,
        2 * (cellWeight p hp s * b s * (φ s * deriv ψ s - deriv φ s * ψ s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      unfold transportAction
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem cell_weighted_schur (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * (cellB11 p hp s - cellB12 p hp s / cellB22 p hp s * cellB12 p hp s) =
      (p - 1) / waveD p hp s := by
  have hr := phaseRadius_pos p hp s
  have hB0 := ne_of_gt (cellB22_pos p hp s)
  have hd0 := ne_of_gt (waveD_pos p hp s)
  have hpow0 : phaseRadius p hp s ^ (p - 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hpow : phaseRadius p hp s ^ (2 * p - 4) =
      phaseRadius p hp s ^ p * phaseRadius p hp s ^ (p - 4) := by
    simpa only [show p + (p - 4) = 2 * p - 4 by ring] using Real.rpow_add hr p (p - 4)
  have hmu : cellWeight p hp s * phaseRadius p hp s ^ p = 1 := by
    unfold cellWeight
    rw [← Real.rpow_add hr]
    simp
  calc
    _ = cellWeight p hp s *
        (cellB11 p hp s * cellB22 p hp s - cellB12 p hp s ^ 2) / cellB22 p hp s := by
      field_simp [hB0]
    _ = cellWeight p hp s * ((p - 1) * phaseRadius p hp s ^ (2 * p - 4)) / cellB22 p hp s := by
      rw [cellB_determinant]
    _ = (p - 1) * (cellWeight p hp s * phaseRadius p hp s ^ p) / waveD p hp s := by
      rw [hpow]
      dsimp [cellB22]
      field_simp [hpow0, hd0]
    _ = _ := by rw [hmu]; ring

theorem transport_remainder_cos (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * (cellB11 p hp s - cellB12 p hp s / cellB22 p hp s * cellB12 p hp s) *
      wave p hp s * wave p hp s =
      (p - 1) * Real.cos (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s) := by
  rw [cell_weighted_schur, waveD_eq]
  have hr0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  dsimp [wave]
  field_simp [hr0, hD0]

theorem transport_remainder_sin (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * (cellB11 p hp s - cellB12 p hp s / cellB22 p hp s * cellB12 p hp s) *
      waveSlope p hp s * waveSlope p hp s =
      (p - 1) * Real.sin (chi p hp s) ^ 2 / phaseDenominator p (chi p hp s) := by
  rw [cell_weighted_schur, waveD_eq]
  have hr0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  dsimp [waveSlope]
  field_simp [hr0, hD0]

theorem transport_remainder_cross (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * (cellB11 p hp s - cellB12 p hp s / cellB22 p hp s * cellB12 p hp s) *
      wave p hp s * waveSlope p hp s =
      (p - 1) * Real.cos (chi p hp s) * Real.sin (chi p hp s) /
        phaseDenominator p (chi p hp s) := by
  rw [cell_weighted_schur, waveD_eq]
  have hr0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 := ne_of_gt (phaseDenominator_pos p (chi p hp s) hp)
  dsimp [wave, waveSlope]
  field_simp [hr0, hD0]

theorem transport_remainder_second (p : ℝ) (hp : 1 < p) (φ ψ : ℝ → ℝ) (s : ℝ) :
    cellWeight p hp s * (cellB12 p hp s - cellB12 p hp s / cellB22 p hp s * cellB22 p hp s) *
      φ s * ψ s = 0 := by
  have hB0 := ne_of_gt (cellB22_pos p hp s)
  field_simp [hB0]
  ring

theorem transport_skew_integral_first (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * cellB12 p hp s *
      (wave p hp s * deriv (waveSlope p hp) s - deriv (wave p hp) s * waveSlope p hp s)) = 0 := by
  have hf : (fun s => cellWeight p hp s * cellB12 p hp s *
      (wave p hp s * deriv (waveSlope p hp) s - deriv (wave p hp) s * waveSlope p hp s)) =
      (fun s => -(p - 1) * (cellB12 p hp s / cellB22 p hp s)) := by
    funext s
    rw [deriv_wave]
    have hB0 := ne_of_gt (cellB22_pos p hp s)
    calc
      _ = (cellB12 p hp s / cellB22 p hp s) *
          (cellWeight p hp s * cellB22 p hp s * cellWronskian p hp s) := by
        dsimp [cellWronskian]
        field_simp [hB0]
      _ = _ := by rw [cell_weighted_wronskian]; ring
  rw [hf, intervalIntegral.integral_const_mul, integral_cell_ratio]
  ring

theorem transport_skew_integral_second (p : ℝ) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * cellB22 p hp s *
      (wave p hp s * deriv (waveSlope p hp) s - deriv (wave p hp) s * waveSlope p hp s)) =
      -(Real.pi * p) := by
  have hf : (fun s => cellWeight p hp s * cellB22 p hp s *
      (wave p hp s * deriv (waveSlope p hp) s - deriv (wave p hp) s * waveSlope p hp s)) =
      (fun _ => -(p - 1)) := by
    funext s
    rw [deriv_wave]
    convert! cell_weighted_wronskian p hp s using 1
    dsimp [cellWronskian]
    ring
  rw [hf]
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  simp [intervalIntegral.integral_const, profilePeriod]
  field_simp [hp0]
  ring

theorem transport_first_diag_wave (p : ℝ) (hp : 1 < p) :
    transportMoment p hp (cellB11 p hp) (cellB12 p hp) (wave p hp) (wave p hp) = Real.pi * p := by
  have h := transportMoment_symmetry p hp (cellB11 p hp) (cellB12 p hp)
    (wave p hp) (wave p hp) (cellB11_contDiff p hp) (cellB12_contDiff p hp)
    (wave_contDiff p hp) (wave_contDiff p hp) (cellB12_periodic p hp)
    (wave_periodic p hp) (wave_periodic p hp)
  simp only [transport_remainder_cos, integral_frame_cos] at h
  linarith

theorem transport_first_diag_slope (p : ℝ) (hp : 1 < p) :
    transportMoment p hp (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) (waveSlope p hp) = Real.pi * p := by
  have h := transportMoment_symmetry p hp (cellB11 p hp) (cellB12 p hp)
    (waveSlope p hp) (waveSlope p hp) (cellB11_contDiff p hp) (cellB12_contDiff p hp)
    (waveSlope_contDiff p hp) (waveSlope_contDiff p hp) (cellB12_periodic p hp)
    (waveSlope_periodic p hp) (waveSlope_periodic p hp)
  simp only [transport_remainder_sin, integral_frame_sin] at h
  linarith

theorem transport_first_cross_sum (p : ℝ) (hp : 1 < p) :
    transportMoment p hp (cellB11 p hp) (cellB12 p hp) (wave p hp) (waveSlope p hp) +
      transportMoment p hp (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) (wave p hp) = 0 := by
  have h := transportMoment_symmetry p hp (cellB11 p hp) (cellB12 p hp)
    (wave p hp) (waveSlope p hp) (cellB11_contDiff p hp) (cellB12_contDiff p hp)
    (wave_contDiff p hp) (waveSlope_contDiff p hp) (cellB12_periodic p hp)
    (wave_periodic p hp) (waveSlope_periodic p hp)
  simpa only [transport_remainder_cross, integral_frame_cross, mul_zero] using h

theorem transport_first_cross_diff (p : ℝ) (hp : 1 < p) :
    transportMoment p hp (cellB11 p hp) (cellB12 p hp) (wave p hp) (waveSlope p hp) -
      transportMoment p hp (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) (wave p hp) = 0 := by
  have h := transportMoment_skew p hp (cellB11 p hp) (cellB12 p hp)
    (wave p hp) (waveSlope p hp) (cellB11_contDiff p hp) (cellB12_contDiff p hp)
    (wave_contDiff p hp) (waveSlope_contDiff p hp)
  simpa only [transport_skew_integral_first, mul_zero] using h

theorem transport_second_symmetric_zero (p : ℝ) (hp : 1 < p) (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφT : Function.Periodic φ (profilePeriod p)) (hψT : Function.Periodic ψ (profilePeriod p)) :
    transportMoment p hp (cellB12 p hp) (cellB22 p hp) φ ψ +
      transportMoment p hp (cellB12 p hp) (cellB22 p hp) ψ φ = 0 := by
  have h := transportMoment_symmetry p hp (cellB12 p hp) (cellB22 p hp) φ ψ
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) hφ hψ (cellB22_periodic p hp) hφT hψT
  simpa only [transport_remainder_second, intervalIntegral.integral_zero, mul_zero] using h

theorem transport_second_cross_diff (p : ℝ) (hp : 1 < p) :
    transportMoment p hp (cellB12 p hp) (cellB22 p hp) (wave p hp) (waveSlope p hp) -
      transportMoment p hp (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) (wave p hp) =
      -(2 * Real.pi * p) := by
  have h := transportMoment_skew p hp (cellB12 p hp) (cellB22 p hp)
    (wave p hp) (waveSlope p hp) (cellB12_contDiff p hp) (cellB22_contDiff p hp)
    (wave_contDiff p hp) (waveSlope_contDiff p hp)
  rw [transport_skew_integral_second] at h
  linarith

def profileMode (p : ℝ) (hp : 1 < p) : Fin 2 → ℝ → ℝ := ![wave p hp, waveSlope p hp]

def transportMatrixFirst (p : ℝ) (hp : 1 < p) : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  transportMoment p hp (cellB11 p hp) (cellB12 p hp) (profileMode p hp a) (profileMode p hp b)

def transportMatrixSecond (p : ℝ) (hp : 1 < p) : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  transportMoment p hp (cellB12 p hp) (cellB22 p hp) (profileMode p hp a) (profileMode p hp b)

/-- The first exact transport matrix: `pi*p*I2`, source equation (3.18). -/
theorem transportMatrixFirst_eq (p : ℝ) (hp : 1 < p) :
    transportMatrixFirst p hp = !![Real.pi * p, 0; 0, Real.pi * p] := by
  have hs := transport_first_cross_sum p hp
  have hd := transport_first_cross_diff p hp
  have h01 : transportMoment p hp (cellB11 p hp) (cellB12 p hp) (wave p hp) (waveSlope p hp) = 0 := by
    linarith
  have h10 : transportMoment p hp (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) (wave p hp) = 0 := by
    linarith
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [transportMatrixFirst, profileMode, transport_first_diag_wave, transport_first_diag_slope, h01, h10]

/-- The second exact transport matrix: `pi*p*[[0,-1],[1,0]]`. -/
theorem transportMatrixSecond_eq (p : ℝ) (hp : 1 < p) :
    transportMatrixSecond p hp = !![0, -(Real.pi * p); Real.pi * p, 0] := by
  have h00 := transport_second_symmetric_zero p hp (wave p hp) (wave p hp)
    (wave_contDiff p hp) (wave_contDiff p hp) (wave_periodic p hp) (wave_periodic p hp)
  have h11 := transport_second_symmetric_zero p hp (waveSlope p hp) (waveSlope p hp)
    (waveSlope_contDiff p hp) (waveSlope_contDiff p hp) (waveSlope_periodic p hp) (waveSlope_periodic p hp)
  have hs := transport_second_symmetric_zero p hp (wave p hp) (waveSlope p hp)
    (wave_contDiff p hp) (waveSlope_contDiff p hp) (wave_periodic p hp) (waveSlope_periodic p hp)
  have hd := transport_second_cross_diff p hp
  have he00 : transportMoment p hp (cellB12 p hp) (cellB22 p hp) (wave p hp) (wave p hp) = 0 := by linarith
  have he11 : transportMoment p hp (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) (waveSlope p hp) = 0 := by linarith
  have he01 : transportMoment p hp (cellB12 p hp) (cellB22 p hp) (wave p hp) (waveSlope p hp) = -(Real.pi * p) := by linarith
  have he10 : transportMoment p hp (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) (wave p hp) = Real.pi * p := by linarith
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [transportMatrixSecond, profileMode, he00, he11, he01, he10]

end

end WeightedCalderon.Profile
