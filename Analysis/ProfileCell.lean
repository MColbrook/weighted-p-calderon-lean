module

public import ProfileInverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual periodic Wolff cell coefficients and homogeneous solutions

This module verifies the coefficient formulas, integrating factor,
weighted Wronskian and two actual homogeneous solutions in Colbrook's
Section 3.2. It builds on the constructed inverse phase and nonlinear
profile ODE, rather than assuming any profile equation. Mathlib's
real-power, derivative and trigonometric proofs are reused.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def cellWeight (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ := phaseRadius p hp s ^ (-p)

def cellB11 (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s ^ (p - 4) *
    ((p - 1) * wave p hp s ^ 2 + waveSlope p hp s ^ 2)

def cellB12 (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s ^ (p - 4) * (p - 2) * wave p hp s * waveSlope p hp s

def cellB22 (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s ^ (p - 4) * waveD p hp s

def cellWronskian (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  wave p hp s * deriv (waveSlope p hp) s - waveSlope p hp s ^ 2

/-- The actual second-order periodic linearized cell operator. -/
def cellOperator (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (p - 1) * (cellB11 p hp s * v s + cellB12 p hp s * deriv v s) +
    deriv (fun t => cellB12 p hp t * v t + cellB22 p hp t * deriv v t) s

theorem cellWeight_pos (p : ℝ) (hp : 1 < p) (s : ℝ) : 0 < cellWeight p hp s :=
  Real.rpow_pos_of_pos (phaseRadius_pos p hp s) _

theorem cellB22_pos (p : ℝ) (hp : 1 < p) (s : ℝ) : 0 < cellB22 p hp s :=
  mul_pos (Real.rpow_pos_of_pos (phaseRadius_pos p hp s) _) (waveD_pos p hp s)

theorem cellWronskian_eq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWronskian p hp s = -(p - 1) * phaseRadius p hp s ^ 4 / waveD p hp s :=
  wave_wronskian p hp s

theorem cellWronskian_neg (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWronskian p hp s < 0 := by
  rw [cellWronskian_eq]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hp))
      (pow_pos (phaseRadius_pos p hp s) _)) (waveD_pos p hp s)

theorem phaseRadius_rpow_add_two (p : ℝ) (hp : 1 < p) (s q : ℝ) :
    phaseRadius p hp s ^ (q + 2) = phaseRadius p hp s ^ q * phaseRadius p hp s ^ 2 := by
  simpa only [Real.rpow_two] using Real.rpow_add (phaseRadius_pos p hp s) q (2 : ℝ)

/-- Exact constant weighted Wronskian in equation (3.15). -/
theorem cell_weighted_wronskian (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s * cellB22 p hp s * cellWronskian p hp s = -(p - 1) := by
  have hr := phaseRadius_pos p hp s
  have hd0 : waveD p hp s ≠ 0 := ne_of_gt (waveD_pos p hp s)
  have hpow : phaseRadius p hp s ^ (-p) * phaseRadius p hp s ^ (p - 4) *
      phaseRadius p hp s ^ 4 = 1 := by
    have hpow2 : phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 =
        phaseRadius p hp s ^ (p - 2) := by
      symm
      simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
    have hpow3 : phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s ^ 2 =
        phaseRadius p hp s ^ p := by
      symm
      simpa only [show p - 2 + 2 = p by ring] using phaseRadius_rpow_add_two p hp s (p - 2)
    calc
      _ = phaseRadius p hp s ^ (-p) * ((phaseRadius p hp s ^ (p - 4) *
          phaseRadius p hp s ^ 2) * phaseRadius p hp s ^ 2) := by ring
      _ = phaseRadius p hp s ^ (-p) * phaseRadius p hp s ^ p := by rw [hpow2, hpow3]
      _ = 1 := by rw [← Real.rpow_add hr]; simp
  calc
    _ = -(p - 1) * (phaseRadius p hp s ^ (-p) * phaseRadius p hp s ^ (p - 4) *
        phaseRadius p hp s ^ 4) := by
      dsimp [cellWeight, cellB22]
      rw [cellWronskian_eq]
      field_simp [hd0]
    _ = -(p - 1) := by rw [hpow]; ring

theorem cellB12_div_cellB22 (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB12 p hp s / cellB22 p hp s =
      (p - 2) * wave p hp s * waveSlope p hp s / waveD p hp s := by
  have hpow0 : phaseRadius p hp s ^ (p - 4) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (phaseRadius_pos p hp s) _)
  have hd0 : waveD p hp s ≠ 0 := ne_of_gt (waveD_pos p hp s)
  dsimp [cellB12, cellB22]
  field_simp [hpow0, hd0]

theorem cellB12_div_cellB22_angle (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB12 p hp s / cellB22 p hp s =
      (p - 2) * Real.sin (chi p hp s) * Real.cos (chi p hp s) /
        phaseDenominator p (chi p hp s) := by
  rw [cellB12_div_cellB22, waveD_eq]
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  dsimp [wave, waveSlope]
  field_simp [hr0, hD0]

/-- The integrating factor is differentiated, not postulated. -/
theorem cellWeight_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (cellWeight p hp)
      (cellWeight p hp s * p * (cellB12 p hp s / cellB22 p hp s)) s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (-p - 1) * phaseRadius p hp s =
      phaseRadius p hp s ^ (-p) := by
    symm
    simpa only [show -p - 1 + 1 = -p by ring] using Real.rpow_add_one hr0 (-p - 1)
  apply ((phaseRadius_hasDerivAt p hp s).rpow_const (p := -p) (Or.inl hr0)).congr_deriv
  rw [cellB12_div_cellB22_angle]
  dsimp [cellWeight]
  calc
    _ = (phaseRadius p hp s ^ (-p - 1) * phaseRadius p hp s) * p *
        ((p - 2) * Real.sin (chi p hp s) * Real.cos (chi p hp s) /
          phaseDenominator p (chi p hp s)) := by ring
    _ = _ := by rw [hpow]

theorem cellWeight_log_derivative (p : ℝ) (hp : 1 < p) (s : ℝ) :
    deriv (cellWeight p hp) s / cellWeight p hp s =
      p * (cellB12 p hp s / cellB22 p hp s) := by
  rw [(cellWeight_hasDerivAt p hp s).deriv]
  have hmu0 : cellWeight p hp s ≠ 0 := ne_of_gt (cellWeight_pos p hp s)
  field_simp [hmu0]

theorem cellWeight_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (cellWeight p hp) (profilePeriod p) := by
  intro s
  simp [cellWeight, phaseRadius_periodic p hp s]

theorem cellB11_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (cellB11 p hp) (profilePeriod p) := by
  intro s
  simp [cellB11, phaseRadius_periodic p hp s, wave_periodic p hp s, waveSlope_periodic p hp s]

theorem cellB12_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (cellB12 p hp) (profilePeriod p) := by
  intro s
  simp [cellB12, phaseRadius_periodic p hp s, wave_periodic p hp s, waveSlope_periodic p hp s]

theorem cellB22_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (cellB22 p hp) (profilePeriod p) := by
  intro s
  simp [cellB22, waveD, phaseRadius_periodic p hp s,
    wave_periodic p hp s, waveSlope_periodic p hp s]

/-- The tensor's first row on the profile vector equals `(p-1)*J1(q)`. -/
theorem cellB_times_profile_first (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB11 p hp s * wave p hp s + cellB12 p hp s * waveSlope p hp s =
      (p - 1) * profileFluxFirst p hp s := by
  have hnorm := wave_sum_sq p hp s
  rw [deriv_wave] at hnorm
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  calc
    _ = (p - 1) * (phaseRadius p hp s ^ (p - 4) *
        (wave p hp s ^ 2 + waveSlope p hp s ^ 2) * wave p hp s) := by
      dsimp [cellB11, cellB12]; ring
    _ = (p - 1) * (phaseRadius p hp s ^ (p - 2) * wave p hp s) := by
      rw [hnorm, ← hpow]
    _ = _ := by rw [← profileFluxFirst_eq]

/-- The tensor's second row on the profile vector equals `(p-1)*J2(q)`. -/
theorem cellB_times_profile_second (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB12 p hp s * wave p hp s + cellB22 p hp s * waveSlope p hp s =
      (p - 1) * profileFluxSecond p hp s := by
  have hnorm := wave_sum_sq p hp s
  rw [deriv_wave] at hnorm
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  calc
    _ = (p - 1) * (phaseRadius p hp s ^ (p - 4) *
        (wave p hp s ^ 2 + waveSlope p hp s ^ 2) * waveSlope p hp s) := by
      dsimp [cellB12, cellB22, waveD]; ring
    _ = (p - 1) * (phaseRadius p hp s ^ (p - 2) * waveSlope p hp s) := by
      rw [hnorm, ← hpow]
    _ = _ := by rw [← profileFluxSecond_eq]

/-- Differentiating the actual profile norm fixes the radial derivative. -/
theorem phaseRadius_mul_deriv (p : ℝ) (hp : 1 < p) (s : ℝ) :
    phaseRadius p hp s * deriv (phaseRadius p hp) s =
      wave p hp s * waveSlope p hp s + waveSlope p hp s * deriv (waveSlope p hp) s := by
  have hnorm : (fun t => wave p hp t ^ 2 + waveSlope p hp t ^ 2) =
      (fun t => phaseRadius p hp t ^ 2) := by
    funext t
    simpa only [deriv_wave] using wave_sum_sq p hp t
  have hleft := ((wave_hasDerivAt p hp s).pow 2).add
    (((waveSlope_hasDerivAt p hp s).differentiableAt.hasDerivAt).pow 2)
  have hright := (((phaseRadius_hasDerivAt p hp s).differentiableAt.hasDerivAt).pow 2)
  change HasDerivAt (fun t => wave p hp t ^ 2 + waveSlope p hp t ^ 2) _ s at hleft
  change HasDerivAt (fun t => phaseRadius p hp t ^ 2) _ s at hright
  rw [hnorm] at hleft
  have heq := hleft.unique hright
  norm_num at heq
  nlinarith

/-- The first nonlinear flux derivative is the actual first linearized row. -/
theorem profileFluxFirst_hasDerivAt_cell (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (profileFluxFirst p hp)
      (cellB11 p hp s * waveSlope p hp s +
        cellB12 p hp s * deriv (waveSlope p hp) s) s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hR := (phaseRadius_hasDerivAt p hp s).differentiableAt.hasDerivAt
  have hpow := hR.rpow_const (p := p - 2) (Or.inl hr0)
  have hf : profileFluxFirst p hp =
      (fun t => phaseRadius p hp t ^ (p - 2) * wave p hp t) :=
    funext (profileFluxFirst_eq p hp)
  rw [hf]
  apply (hpow.mul (wave_hasDerivAt p hp s)).congr_deriv
  have hpow1 : phaseRadius p hp s ^ (p - 2 - 1) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s := by
    simpa only [show p - 4 + 1 = p - 2 - 1 by ring] using Real.rpow_add_one hr0 (p - 4)
  have hpow2 : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  rw [hpow1, hpow2]
  calc
    _ = phaseRadius p hp s ^ (p - 4) *
        ((p - 2) * wave p hp s * (phaseRadius p hp s * deriv (phaseRadius p hp) s) +
          phaseRadius p hp s ^ 2 * waveSlope p hp s) := by ring
    _ = phaseRadius p hp s ^ (p - 4) *
        ((p - 2) * wave p hp s * (wave p hp s * waveSlope p hp s +
          waveSlope p hp s * deriv (waveSlope p hp) s) +
          (wave p hp s ^ 2 + waveSlope p hp s ^ 2) * waveSlope p hp s) := by
      rw [phaseRadius_mul_deriv, ← wave_sum_sq, deriv_wave]
    _ = _ := by dsimp [cellB11, cellB12]; ring

/-- The second nonlinear flux derivative is the actual second linearized row. -/
theorem profileFluxSecond_hasDerivAt_cell (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (profileFluxSecond p hp)
      (cellB12 p hp s * waveSlope p hp s +
        cellB22 p hp s * deriv (waveSlope p hp) s) s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hR := (phaseRadius_hasDerivAt p hp s).differentiableAt.hasDerivAt
  have hZ := (waveSlope_hasDerivAt p hp s).differentiableAt.hasDerivAt
  have hpow := hR.rpow_const (p := p - 2) (Or.inl hr0)
  have hf : profileFluxSecond p hp =
      (fun t => phaseRadius p hp t ^ (p - 2) * waveSlope p hp t) :=
    funext (profileFluxSecond_eq p hp)
  rw [hf]
  apply (hpow.mul hZ).congr_deriv
  have hpow1 : phaseRadius p hp s ^ (p - 2 - 1) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s := by
    simpa only [show p - 4 + 1 = p - 2 - 1 by ring] using Real.rpow_add_one hr0 (p - 4)
  have hpow2 : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  rw [hpow1, hpow2]
  calc
    _ = phaseRadius p hp s ^ (p - 4) *
        ((p - 2) * waveSlope p hp s * (phaseRadius p hp s * deriv (phaseRadius p hp) s) +
          phaseRadius p hp s ^ 2 * deriv (waveSlope p hp) s) := by ring
    _ = phaseRadius p hp s ^ (p - 4) *
        ((p - 2) * waveSlope p hp s * (wave p hp s * waveSlope p hp s +
          waveSlope p hp s * deriv (waveSlope p hp) s) +
          (wave p hp s ^ 2 + waveSlope p hp s ^ 2) * deriv (waveSlope p hp) s) := by
      rw [phaseRadius_mul_deriv, ← wave_sum_sq, deriv_wave]
    _ = _ := by dsimp [cellB12, cellB22, waveD]; ring

/-- The amplitude mode is an actual homogeneous solution of the cell equation. -/
theorem cellOperator_wave (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellOperator p hp (wave p hp) s = 0 := by
  have hf : (fun t => cellB12 p hp t * wave p hp t + cellB22 p hp t * deriv (wave p hp) t) =
      (fun t => (p - 1) * profileFluxSecond p hp t) := by
    funext t
    rw [deriv_wave]
    exact cellB_times_profile_second p hp t
  unfold cellOperator
  rw [deriv_wave, cellB_times_profile_first, hf]
  rw [((profileFluxSecond_hasDerivAt p hp s).const_mul (p - 1)).deriv]
  ring

/-- The phase mode is an actual homogeneous solution of the cell equation. -/
theorem cellOperator_waveSlope (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellOperator p hp (waveSlope p hp) s = 0 := by
  have hf : (fun t => cellB12 p hp t * waveSlope p hp t +
      cellB22 p hp t * deriv (waveSlope p hp) t) =
      (fun t => -(p - 1) * profileFluxFirst p hp t) := by
    funext t
    exact ((profileFluxSecond_hasDerivAt_cell p hp t).deriv.symm).trans
      (profileFluxSecond_hasDerivAt p hp t).deriv
  unfold cellOperator
  rw [hf, ((profileFluxFirst_hasDerivAt_cell p hp s).const_mul (-(p - 1))).deriv]
  ring

/-- All real powers of the positive actual radius are globally smooth. -/
theorem phaseRadius_rpow_contDiff (p : ℝ) (hp : 1 < p) (q : ℝ) :
    ContDiff ℝ ∞ (fun s => phaseRadius p hp s ^ q) :=
  (phaseRadius_contDiff p hp).rpow_const_of_ne (fun s => ne_of_gt (phaseRadius_pos p hp s))

theorem cellWeight_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (cellWeight p hp) :=
  phaseRadius_rpow_contDiff p hp (-p)

theorem cellB11_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (cellB11 p hp) :=
  (phaseRadius_rpow_contDiff p hp (p - 4)).mul
    ((contDiff_const.mul ((wave_contDiff p hp).pow 2)).add ((waveSlope_contDiff p hp).pow 2))

theorem cellB12_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (cellB12 p hp) :=
  (((phaseRadius_rpow_contDiff p hp (p - 4)).mul contDiff_const).mul
    (wave_contDiff p hp)).mul (waveSlope_contDiff p hp)

theorem cellB22_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (cellB22 p hp) :=
  (phaseRadius_rpow_contDiff p hp (p - 4)).mul
    (((wave_contDiff p hp).pow 2).add (contDiff_const.mul ((waveSlope_contDiff p hp).pow 2)))

/-- The exact planar determinant in equation (3.13). -/
theorem cellB_determinant (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB11 p hp s * cellB22 p hp s - cellB12 p hp s ^ 2 =
      (p - 1) * phaseRadius p hp s ^ (2 * p - 4) := by
  have hr := phaseRadius_pos p hp s
  have hnorm := wave_sum_sq p hp s
  rw [deriv_wave] at hnorm
  have hpow2 : phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 =
      phaseRadius p hp s ^ (p - 2) := by
    symm
    simpa only [show p - 4 + 2 = p - 2 by ring] using phaseRadius_rpow_add_two p hp s (p - 4)
  have hpow : (phaseRadius p hp s ^ (p - 4)) ^ 2 * phaseRadius p hp s ^ 4 =
      phaseRadius p hp s ^ (2 * p - 4) := by
    calc
      _ = (phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2) *
          (phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2) := by ring
      _ = phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s ^ (p - 2) := by rw [hpow2]
      _ = phaseRadius p hp s ^ ((p - 2) + (p - 2)) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ = (p - 1) * (phaseRadius p hp s ^ (p - 4)) ^ 2 *
        (wave p hp s ^ 2 + waveSlope p hp s ^ 2) ^ 2 := by
      dsimp [cellB11, cellB12, cellB22, waveD]
      ring
    _ = (p - 1) * ((phaseRadius p hp s ^ (p - 4)) ^ 2 * phaseRadius p hp s ^ 4) := by
      rw [hnorm]; ring
    _ = _ := by rw [hpow]

theorem cellB_determinant_pos (p : ℝ) (hp : 1 < p) (s : ℝ) :
    0 < cellB11 p hp s * cellB22 p hp s - cellB12 p hp s ^ 2 := by
  rw [cellB_determinant]
  exact mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos (phaseRadius_pos p hp s) _)

/-- Expanding the actual divergence-form cell operator gives its scalar
second-order coefficients; all coefficient differentiability is proved above. -/
theorem cellOperator_expanded (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ)
    (hv : DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) s) :
    cellOperator p hp v s =
      cellB22 p hp s * deriv (deriv v) s +
      (p * cellB12 p hp s + deriv (cellB22 p hp) s) * deriv v s +
      ((p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) * v s := by
  have hB12 := ((cellB12_contDiff p hp).differentiable (by simp)).differentiableAt (x := s)
  have hB22 := ((cellB22_contDiff p hp).differentiable (by simp)).differentiableAt (x := s)
  have hd : HasDerivAt
      (fun t => cellB12 p hp t * v t + cellB22 p hp t * deriv v t)
      (deriv (cellB12 p hp) s * v s + cellB12 p hp s * deriv v s +
        (deriv (cellB22 p hp) s * deriv v s + cellB22 p hp s * deriv (deriv v) s)) s := by
    convert! (hB12.hasDerivAt.mul hv.hasDerivAt).add (hB22.hasDerivAt.mul hv'.hasDerivAt) using 1
  unfold cellOperator
  rw [hd.deriv]
  ring

/-- The amplitude mode satisfies the expanded second-order equation. -/
theorem wave_expanded_cell_ode (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB22 p hp s * deriv (waveSlope p hp) s +
      (p * cellB12 p hp s + deriv (cellB22 p hp) s) * waveSlope p hp s +
      ((p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) * wave p hp s = 0 := by
  have hw := (wave_hasDerivAt p hp s).differentiableAt
  have hz := (waveSlope_hasDerivAt p hp s).differentiableAt
  have heq : deriv (wave p hp) = waveSlope p hp := funext (deriv_wave p hp)
  have hw' : DifferentiableAt ℝ (deriv (wave p hp)) s := by rw [heq]; exact hz
  have h := cellOperator_expanded p hp (wave p hp) s hw hw'
  rw [cellOperator_wave, heq] at h
  exact h.symm

/-- The phase mode satisfies the expanded second-order equation. -/
theorem waveSlope_expanded_cell_ode (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellB22 p hp s * deriv (deriv (waveSlope p hp)) s +
      (p * cellB12 p hp s + deriv (cellB22 p hp) s) * deriv (waveSlope p hp) s +
      ((p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) * waveSlope p hp s = 0 := by
  have hz := (waveSlope_hasDerivAt p hp s).differentiableAt
  have hz' : DifferentiableAt ℝ (deriv (waveSlope p hp)) s := by
    have h : ContDiff ℝ 2 (waveSlope p hp) := (waveSlope_contDiff p hp).of_le (by simp)
    exact h.differentiable_deriv_two.differentiableAt
  have h := cellOperator_expanded p hp (waveSlope p hp) s hz hz'
  rw [cellOperator_waveSlope] at h
  exact h.symm

end

end WeightedCalderon.Profile
