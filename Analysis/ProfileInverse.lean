module

public import ProfileProof
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Order.Hom.Set
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FunProp

/-!
# The genuine inverse phase and the periodic Wolff profile

This continues the explicit profile calculations in Colbrook's manuscript,
Section 3.1, using Mathlib's intermediate-value theorem, continuity of
order isomorphisms, smooth inverse theorem, and derivative rules. The
underlying wave is attributed by the manuscript to Wolff and Salo--Zhong.
Every existence statement below is constructed, rather than supplied as
an analytic hypothesis.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

/-- Smoothness of the explicitly given phase. -/
theorem phase_contDiff (p : ℝ) : ContDiff ℝ ∞ (phase p) := by
  unfold phase
  fun_prop

/-- The phase reaches every real number, for every real `p>1`. -/
theorem phase_surjective (p : ℝ) (hp : 1 < p) : Function.Surjective (phase p) := by
  intro y
  let a : ℝ := p / (2 * (p - 1))
  let b : ℝ := (p - 2) / (4 * (p - 1))
  have ha : 0 < a := div_pos (lt_trans zero_lt_one hp)
    (mul_pos (by norm_num) (sub_pos.mpr hp))
  let t : ℝ := (abs y + abs b + 1) / a
  have hat : a * t = abs y + abs b + 1 := by
    dsimp [t]
    field_simp [ne_of_gt ha]
  have hb (x : ℝ) : abs (b * Real.sin (2 * x)) ≤ abs b := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * x)) (abs_nonneg b)
  apply mem_range_of_exists_le_of_exists_ge (phase_contDiff p).continuous
  · refine ⟨t, ?_⟩
    change -a * t + b * Real.sin (2 * t) ≤ y
    have hbt := (abs_le.mp (hb t)).2
    nlinarith [neg_abs_le y]
  · refine ⟨-t, ?_⟩
    change y ≤ -a * -t + b * Real.sin (2 * -t)
    have hbt := (abs_le.mp (hb (-t))).1
    nlinarith [le_abs_self y]

/-- The decreasing phase as an order isomorphism to the dual real order. -/
def phaseOrderIso (p : ℝ) (hp : 1 < p) : ℝ ≃o ℝᵒᵈ :=
  StrictMono.orderIsoOfSurjective (fun t : ℝ => (phase p t : ℝᵒᵈ))
    (phase_strictAnti p hp) (phase_surjective p hp)

/-- The phase is a global homeomorphism of the real line. -/
def phaseHomeomorph (p : ℝ) (hp : 1 < p) : ℝ ≃ₜ ℝ :=
  (phaseOrderIso p hp).toHomeomorph

@[simp] theorem phaseHomeomorph_apply (p : ℝ) (hp : 1 < p) (x : ℝ) :
    phaseHomeomorph p hp x = phase p x := rfl

/-- The actual inverse angular parameter `chi(s)` in Section 3.1. -/
def chi (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ := (phaseHomeomorph p hp).symm s

@[simp] theorem phase_chi (p : ℝ) (hp : 1 < p) (s : ℝ) :
    phase p (chi p hp s) = s := (phaseHomeomorph p hp).apply_symm_apply s

@[simp] theorem chi_phase (p : ℝ) (hp : 1 < p) (x : ℝ) :
    chi p hp (phase p x) = x := (phaseHomeomorph p hp).symm_apply_apply x

/-- Continuity of the inverse is obtained from the constructed homeomorphism. -/
theorem chi_continuous (p : ℝ) (hp : 1 < p) : Continuous (chi p hp) :=
  (phaseHomeomorph p hp).symm.continuous

/-- The inverse phase is smooth everywhere. -/
theorem chi_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (chi p hp) := by
  apply (phaseHomeomorph p hp).contDiff_symm_deriv
    (f' := fun x => -(phaseDenominator p x) / (p - 1))
  · intro x
    exact ne_of_lt (div_neg_of_neg_of_pos
      (neg_neg_of_pos (phaseDenominator_pos p x hp)) (sub_pos.mpr hp))
  · exact fun x => phase_hasDerivAt p x hp
  · exact phase_contDiff p

/-- The inverse derivative, without an assumed inverse-function hypothesis. -/
theorem chi_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (chi p hp) (-(p - 1) / phaseDenominator p (chi p hp s)) s := by
  have hd := phase_hasDerivAt p (chi p hp s) hp
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have hn : -(phaseDenominator p (chi p hp s)) / (p - 1) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hD0) hp0
  have h := hd.of_local_left_inverse (chi_continuous p hp).continuousAt hn
    (Filter.Eventually.of_forall (phase_chi p hp))
  apply h.congr_deriv
  field_simp [hp0, hD0]

/-- One positive phase period decreases the inverse angle by `2*pi`. -/
theorem chi_add_period (p : ℝ) (hp : 1 < p) (s : ℝ) :
    chi p hp (s + profilePeriod p) = chi p hp s - 2 * Real.pi := by
  apply (phase_strictAnti p hp).injective
  rw [phase_chi]
  have h := phase_add_two_pi p (chi p hp s - 2 * Real.pi) hp
  rw [show chi p hp s - 2 * Real.pi + 2 * Real.pi = chi p hp s by ring,
    phase_chi] at h
  linarith

/-- The radius as a function of the actual phase variable `s`. -/
def phaseRadius (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ := radius p (chi p hp s)

/-- The real periodic Wolff profile `w(s)`. -/
def wave (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s * Real.cos (chi p hp s)

/-- The explicit formula for `w'(s)`. -/
def waveSlope (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s * Real.sin (chi p hp s)

theorem phaseRadius_pos (p : ℝ) (hp : 1 < p) (s : ℝ) : 0 < phaseRadius p hp s :=
  radius_pos p _

theorem phaseRadius_contDiff (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (phaseRadius p hp) := by
  have hchi := chi_contDiff p hp
  unfold phaseRadius radius
  fun_prop

theorem wave_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (wave p hp) :=
  (phaseRadius_contDiff p hp).mul (chi_contDiff p hp).cos

theorem waveSlope_contDiff (p : ℝ) (hp : 1 < p) : ContDiff ℝ ∞ (waveSlope p hp) :=
  (phaseRadius_contDiff p hp).mul (chi_contDiff p hp).sin

/-- The radius derivative used in the Wolff-profile ODE. -/
theorem phaseRadius_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (phaseRadius p hp)
      (-(phaseRadius p hp s) * (p - 2) * Real.sin (chi p hp s) *
        Real.cos (chi p hp s) / phaseDenominator p (chi p hp s)) s := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have h := (((chi_hasDerivAt p hp s).sin.pow 2).const_mul
    ((p - 2) / (2 * (p - 1)))).exp
  apply h.congr_deriv
  dsimp [phaseRadius, radius]
  field_simp [hp0, hD0]

/-- The derivative asserted in equation (3.7) of the manuscript. -/
theorem wave_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (wave p hp) (waveSlope p hp s) s := by
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have h := (phaseRadius_hasDerivAt p hp s).mul (chi_hasDerivAt p hp s).cos
  apply h.congr_deriv
  dsimp [waveSlope]
  have hD : (p - 1) - (p - 2) * Real.cos (chi p hp s) ^ 2 =
      phaseDenominator p (chi p hp s) := by
    unfold phaseDenominator
    nlinarith [congrArg (fun t : ℝ => (p - 1) * t)
      (Real.cos_sq_add_sin_sq (chi p hp s))]
  calc
    _ = phaseRadius p hp s * Real.sin (chi p hp s) *
        ((p - 1) - (p - 2) * Real.cos (chi p hp s) ^ 2) /
        phaseDenominator p (chi p hp s) := by ring
    _ = _ := by rw [hD]; field_simp [hD0]

@[simp] theorem deriv_wave (p : ℝ) (hp : 1 < p) (s : ℝ) :
    deriv (wave p hp) s = waveSlope p hp s := (wave_hasDerivAt p hp s).deriv

theorem phaseRadius_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (phaseRadius p hp) (profilePeriod p) := by
  intro s
  simp [phaseRadius, radius, chi_add_period]

theorem wave_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (wave p hp) (profilePeriod p) := by
  intro s
  simp [wave, phaseRadius_periodic p hp s, chi_add_period]

theorem waveSlope_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (waveSlope p hp) (profilePeriod p) := by
  intro s
  simp [waveSlope, phaseRadius_periodic p hp s, chi_add_period]

/-- The genuine profile has the prescribed nonzero squared magnitude. -/
theorem wave_sum_sq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    wave p hp s ^ 2 + deriv (wave p hp) s ^ 2 = phaseRadius p hp s ^ 2 := by
  rw [deriv_wave]
  dsimp [wave, waveSlope]
  calc
    _ = phaseRadius p hp s ^ 2 *
        (Real.cos (chi p hp s) ^ 2 + Real.sin (chi p hp s) ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

theorem wave_sum_sq_pos (p : ℝ) (hp : 1 < p) (s : ℝ) :
    0 < wave p hp s ^ 2 + deriv (wave p hp) s ^ 2 := by
  rw [wave_sum_sq]
  exact sq_pos_of_pos (phaseRadius_pos p hp s)

/-- A fixed positive bound for the actual profile length, uniform in `s`. -/
theorem phaseRadius_lower_bound (p : ℝ) (hp : 1 < p) (s : ℝ) :
    Real.exp (-abs ((p - 2) / (2 * (p - 1)))) ≤ phaseRadius p hp s :=
  radius_lower_bound p _

/-- The positive denominator `d(s)` in equation (3.9). -/
def waveD (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  wave p hp s ^ 2 + (p - 1) * waveSlope p hp s ^ 2

theorem waveD_eq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    waveD p hp s = phaseRadius p hp s ^ 2 * phaseDenominator p (chi p hp s) := by
  dsimp [waveD, wave, waveSlope, phaseDenominator]
  ring

theorem waveD_pos (p : ℝ) (hp : 1 < p) (s : ℝ) : 0 < waveD p hp s := by
  rw [waveD_eq]
  exact mul_pos (sq_pos_of_pos (phaseRadius_pos p hp s)) (phaseDenominator_pos p _ hp)

/-- The inverse derivative in the exact `R,d` notation of the manuscript. -/
theorem chi_hasDerivAt_waveD (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (chi p hp)
      (-(p - 1) * phaseRadius p hp s ^ 2 / waveD p hp s) s := by
  apply (chi_hasDerivAt p hp s).congr_deriv
  rw [waveD_eq]
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  field_simp [hr0, hD0]

/-- Exact logarithmic-radius identity from equation (3.10). -/
theorem log_phaseRadius_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t => Real.log (phaseRadius p hp t))
      (-(p - 2) * wave p hp s * waveSlope p hp s / waveD p hp s) s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  apply ((phaseRadius_hasDerivAt p hp s).log hr0).congr_deriv
  rw [waveD_eq]
  dsimp [wave, waveSlope]
  field_simp [hr0, hD0]

/-- The second derivative of the real profile, given explicitly. -/
theorem waveSlope_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (waveSlope p hp)
      (-(phaseRadius p hp s) * Real.cos (chi p hp s) *
        ((p - 1) + (p - 2) * Real.sin (chi p hp s) ^ 2) /
        phaseDenominator p (chi p hp s)) s := by
  have h := (phaseRadius_hasDerivAt p hp s).mul (chi_hasDerivAt p hp s).sin
  apply h.congr_deriv
  ring

/-- The nonzero Wronskian in equation (3.10). -/
theorem wave_wronskian (p : ℝ) (hp : 1 < p) (s : ℝ) :
    wave p hp s * deriv (waveSlope p hp) s - waveSlope p hp s ^ 2 =
      -(p - 1) * phaseRadius p hp s ^ 4 / waveD p hp s := by
  rw [(waveSlope_hasDerivAt p hp s).deriv, waveD_eq]
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  calc
    _ = -(p - 1) * phaseRadius p hp s ^ 2 *
        (Real.cos (chi p hp s) ^ 2 + Real.sin (chi p hp s) ^ 2) ^ 2 /
        phaseDenominator p (chi p hp s) := by
      dsimp [wave, waveSlope]
      field_simp [hr0, hD0]
      unfold phaseDenominator
      nlinarith [congrArg
        (fun t : ℝ => (p - 1) * Real.cos (chi p hp s) ^ 2 * t)
        (Real.cos_sq_add_sin_sq (chi p hp s))]
    _ = _ := by
      rw [Real.cos_sq_add_sin_sq]
      field_simp [hr0, hD0]

/-- The first normalized nonlinear flux component `R^(p-2)*w`. -/
def profileFluxFirst (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s ^ (p - 1) * Real.cos (chi p hp s)

/-- The second normalized nonlinear flux component `R^(p-2)*w'`. -/
def profileFluxSecond (p : ℝ) (hp : 1 < p) (s : ℝ) : ℝ :=
  phaseRadius p hp s ^ (p - 1) * Real.sin (chi p hp s)

theorem profileFluxFirst_eq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    profileFluxFirst p hp s = phaseRadius p hp s ^ (p - 2) * wave p hp s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 1) =
      phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s := by
    simpa only [show p - 2 + 1 = p - 1 by ring] using Real.rpow_add_one hr0 (p - 2)
  dsimp [profileFluxFirst, wave]
  rw [hpow]
  ring

theorem profileFluxSecond_eq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    profileFluxSecond p hp s = phaseRadius p hp s ^ (p - 2) * waveSlope p hp s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 1) =
      phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s := by
    simpa only [show p - 2 + 1 = p - 1 by ring] using Real.rpow_add_one hr0 (p - 2)
  dsimp [profileFluxSecond, waveSlope]
  rw [hpow]
  ring

/-- The exact nonlinear flux ODE, equation (3.11). -/
theorem profileFluxSecond_hasDerivAt (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (profileFluxSecond p hp) (-(p - 1) * profileFluxFirst p hp s) s := by
  have hr0 : phaseRadius p hp s ≠ 0 := ne_of_gt (phaseRadius_pos p hp s)
  have hD0 : phaseDenominator p (chi p hp s) ≠ 0 :=
    ne_of_gt (phaseDenominator_pos p _ hp)
  have hpow : phaseRadius p hp s ^ (p - 1) =
      phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s := by
    simpa only [show p - 2 + 1 = p - 1 by ring] using Real.rpow_add_one hr0 (p - 2)
  have hRpow : HasDerivAt (fun t => phaseRadius p hp t ^ (p - 1))
      ((-(phaseRadius p hp s) * (p - 2) * Real.sin (chi p hp s) *
        Real.cos (chi p hp s) / phaseDenominator p (chi p hp s)) *
        (p - 1) * phaseRadius p hp s ^ (p - 2)) s := by
    convert (phaseRadius_hasDerivAt p hp s).rpow_const (p := p - 1) (Or.inl hr0) using 1
    congr 2
    ring
  have h := hRpow.mul (chi_hasDerivAt p hp s).sin
  apply h.congr_deriv
  dsimp [profileFluxFirst]
  rw [hpow]
  have hD : 1 + (p - 2) * Real.sin (chi p hp s) ^ 2 =
      phaseDenominator p (chi p hp s) := by
    unfold phaseDenominator
    nlinarith [Real.cos_sq_add_sin_sq (chi p hp s)]
  calc
    _ = -(p - 1) * (phaseRadius p hp s ^ (p - 2) * phaseRadius p hp s) *
        Real.cos (chi p hp s) * (1 + (p - 2) * Real.sin (chi p hp s) ^ 2) /
        phaseDenominator p (chi p hp s) := by ring
    _ = _ := by rw [hD]; field_simp [hD0]

theorem profile_flux_ode (p : ℝ) (hp : 1 < p) (s : ℝ) :
    deriv (profileFluxSecond p hp) s + (p - 1) * profileFluxFirst p hp s = 0 := by
  rw [(profileFluxSecond_hasDerivAt p hp s).deriv]
  ring

/-- The real planar Wolff wave, with ordinary wavelength one. -/
def planeWave (p : ℝ) (hp : 1 < p) (x y : ℝ) : ℝ := Real.exp x * wave p hp y

theorem planeWave_hasDerivAt_first (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    HasDerivAt (fun t => planeWave p hp t y) (Real.exp x * wave p hp y) x :=
  (Real.hasDerivAt_exp x).mul_const _

theorem planeWave_hasDerivAt_second (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    HasDerivAt (fun t => planeWave p hp x t) (Real.exp x * waveSlope p hp y) y :=
  (wave_hasDerivAt p hp y).const_mul _

/-- Actual Euclidean gradient length, defined using the two partial derivatives. -/
def planeGradientLength (p : ℝ) (hp : 1 < p) (x y : ℝ) : ℝ :=
  Real.sqrt (deriv (fun t => planeWave p hp t y) x ^ 2 +
    deriv (fun t => planeWave p hp x t) y ^ 2)

theorem planeGradientLength_eq (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    planeGradientLength p hp x y = Real.exp x * phaseRadius p hp y := by
  unfold planeGradientLength
  rw [(planeWave_hasDerivAt_first p hp x y).deriv,
    (planeWave_hasDerivAt_second p hp x y).deriv]
  have hsq : (Real.exp x * wave p hp y) ^ 2 +
      (Real.exp x * waveSlope p hp y) ^ 2 =
      (Real.exp x * phaseRadius p hp y) ^ 2 := by
    have h := wave_sum_sq p hp y
    rw [deriv_wave] at h
    nlinarith [congrArg (fun t : ℝ => Real.exp x ^ 2 * t) h]
  rw [hsq, Real.sqrt_sq (le_of_lt (mul_pos (Real.exp_pos _) (phaseRadius_pos p hp y)))]

theorem planeGradientLength_pos (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    0 < planeGradientLength p hp x y := by
  rw [planeGradientLength_eq]
  exact mul_pos (Real.exp_pos _) (phaseRadius_pos p hp y)

/-- The literal first nonlinear flux of the planar wave. -/
def planeFluxFirst (p : ℝ) (hp : 1 < p) (x y : ℝ) : ℝ :=
  planeGradientLength p hp x y ^ (p - 2) * deriv (fun t => planeWave p hp t y) x

/-- The literal second nonlinear flux of the planar wave. -/
def planeFluxSecond (p : ℝ) (hp : 1 < p) (x y : ℝ) : ℝ :=
  planeGradientLength p hp x y ^ (p - 2) * deriv (fun t => planeWave p hp x t) y

theorem planeFluxFirst_eq (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    planeFluxFirst p hp x y = Real.exp ((p - 1) * x) * profileFluxFirst p hp y := by
  unfold planeFluxFirst
  rw [planeGradientLength_eq, (planeWave_hasDerivAt_first p hp x y).deriv,
    Real.mul_rpow (le_of_lt (Real.exp_pos x)) (le_of_lt (phaseRadius_pos p hp y))]
  have hpow : Real.exp x ^ (p - 1) = Real.exp x ^ (p - 2) * Real.exp x := by
    simpa only [show p - 2 + 1 = p - 1 by ring] using
      Real.rpow_add_one (ne_of_gt (Real.exp_pos x)) (p - 2)
  have hexp : Real.exp ((p - 1) * x) = Real.exp x ^ (p - 1) := by
    rw [mul_comm, Real.exp_mul]
  rw [hexp, profileFluxFirst_eq, hpow]
  ring

theorem planeFluxSecond_eq (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    planeFluxSecond p hp x y = Real.exp ((p - 1) * x) * profileFluxSecond p hp y := by
  unfold planeFluxSecond
  rw [planeGradientLength_eq, (planeWave_hasDerivAt_second p hp x y).deriv,
    Real.mul_rpow (le_of_lt (Real.exp_pos x)) (le_of_lt (phaseRadius_pos p hp y))]
  have hpow : Real.exp x ^ (p - 1) = Real.exp x ^ (p - 2) * Real.exp x := by
    simpa only [show p - 2 + 1 = p - 1 by ring] using
      Real.rpow_add_one (ne_of_gt (Real.exp_pos x)) (p - 2)
  have hexp : Real.exp ((p - 1) * x) = Real.exp x ^ (p - 1) := by
    rw [mul_comm, Real.exp_mul]
  rw [hexp, profileFluxSecond_eq, hpow]
  ring

/-- Pointwise planar `p`-harmonicity of the actual noncritical Wolff wave.
Both fluxes use the actual partial derivatives and Euclidean gradient length. -/
theorem planeWave_p_harmonic (p : ℝ) (hp : 1 < p) (x y : ℝ) :
    deriv (fun t => planeFluxFirst p hp t y) x +
      deriv (fun t => planeFluxSecond p hp x t) y = 0 := by
  have hx : (fun t => planeFluxFirst p hp t y) =
      (fun t => Real.exp ((p - 1) * t) * profileFluxFirst p hp y) :=
    funext (fun t => planeFluxFirst_eq p hp t y)
  have hy : (fun t => planeFluxSecond p hp x t) =
      (fun t => Real.exp ((p - 1) * x) * profileFluxSecond p hp t) :=
    funext (fun t => planeFluxSecond_eq p hp x t)
  rw [hx, hy]
  have hdx : HasDerivAt
      (fun t : ℝ => Real.exp ((p - 1) * t) * profileFluxFirst p hp y)
      (Real.exp ((p - 1) * x) * (p - 1) * profileFluxFirst p hp y) x := by
    simpa using (((hasDerivAt_id x).const_mul (p - 1)).exp).mul_const (profileFluxFirst p hp y)
  have hdy := (profileFluxSecond_hasDerivAt p hp y).const_mul (Real.exp ((p - 1) * x))
  rw [hdx.deriv, hdy.deriv]
  ring

end

end WeightedCalderon.Profile
