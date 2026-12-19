module

public import TransformedResidualIdentity
public import StripLocalization

/-! A genuinely smooth periodic denominator for the transformed residual. -/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ}

def rawResidualDenominatorFamily (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (z : (Space (n + 2) × ℝ) × ℝ) : ℝ :=
  (kappa p * (correctedJacobianFamily n p hp ell theta z).det *
    phaseRadius p hp z.1.2 ^ (p - 1))⁻¹

theorem rawResidualDenominatorFamily_contDiffOn (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta) :
    ContDiffOn ℝ ∞ (rawResidualDenominatorFamily p hp ell theta) {z | |z.2| < C.radius} := by
  have hA := correctedJacobianFamily_contDiff n p hp ell theta C.ell_smooth C.theta_smooth
  have hdet := contDiff_endomorphism_det n (correctedJacobianFamily n p hp ell theta) hA
  have hR : ContDiff ℝ ∞ (fun z : (Space (n + 2) × ℝ) × ℝ => phaseRadius p hp z.1.2 ^ (p - 1)) :=
    ((phaseRadius_contDiff p hp).comp contDiff_fst.snd).rpow_const_of_ne (fun z => (phaseRadius_pos p hp _).ne')
  intro z hz
  have hne : kappa p * (correctedJacobianFamily n p hp ell theta z).det * phaseRadius p hp z.1.2 ^ (p - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (kappa_pos p hp).ne'
      (correctedJacobianFamily_det_pos n p hp ell theta C z.2 hz z.1.1 z.1.2).ne')
      (Real.rpow_pos_of_pos (phaseRadius_pos p hp _) _).ne'
  exact ((contDiffAt_const.mul hdet.contDiffAt).mul hR.contDiffAt).inv hne |>.contDiffWithinAt

theorem rawResidualDenominatorFamily_periodic (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) :
    IsFastPeriodicFamily (profilePeriod p) (rawResidualDenominatorFamily p hp ell theta) := by
  intro h x s
  have hA := correctedJacobianFamily_periodic n p hp ell theta h x s
  change correctedJacobianFamily n p hp ell theta ((x, s + profilePeriod p), h) =
    correctedJacobianFamily n p hp ell theta ((x, s), h) at hA
  change (kappa p * (correctedJacobianFamily n p hp ell theta ((x, s + profilePeriod p), h)).det *
    phaseRadius p hp (s + profilePeriod p) ^ (p - 1))⁻¹ = _
  rw [hA, phaseRadius_periodic p hp s]
  rfl

theorem exists_smooth_residualDenominator_family (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta) :
    ∃ (H : (Space (n + 2) × ℝ) × ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ δ < C.radius ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ H ∧ IsFastPeriodicFamily (profilePeriod p) H ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius, ∀ y : Space (n + 2),
        H ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h) =
          (kappa p * (fderiv ℝ (correctedFlatten n p hp h ell theta)
            (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).det *
              phaseRadius p hp (flattenInverse p (y 1 / h)) ^ (p - 1))⁻¹ := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨H, hH, hHp, hEq⟩ := exists_smooth_strip_localization C.radius δ (profilePeriod p) hδR
    (rawResidualDenominatorFamily p hp ell theta) (rawResidualDenominatorFamily_contDiffOn p hp ell theta C)
    (rawResidualDenominatorFamily_periodic p hp ell theta)
  refine ⟨H, δ, hδ, hδR, min_le_left _ _, hH, hHp, ?_⟩
  intro h hh hhδ hsmall y
  rw [hEq _ _ h (by rwa [abs_of_pos hh])]
  unfold rawResidualDenominatorFamily
  rw [← pulledJacobian_eq_family n p hp ell theta C h hh.ne' hsmall y]

end

end WeightedCalderon.Profile
