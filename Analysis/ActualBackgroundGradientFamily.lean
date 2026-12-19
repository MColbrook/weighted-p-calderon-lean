module

public import WeakProblem
public import PulledGradientControl
public import ApproximateTransformedGradient

/-!
# A global smooth periodic family for the actual transformed background gradient

The actual background is J_h(X_h y)^T Z_h(a_app)(y), not an independently
postulated vector. A smooth localization of the true inverse coordinates
provides a global periodic family agreeing on a fixed compact target set.
At h=0 its norm is exactly one. Compactness and fast periodicity then give
a uniform positive lower bound for all fast phases and small h.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff

variable {n : ℕ}

def actualTransformedBackgroundGradient (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (y : Space (n + 2)) : Space (n + 2) :=
  (fderiv ℝ (correctedFlatten n p hp h ell theta)
    (correctedFlattenInverse n p hp ell theta C h hh hsmall y)).adjoint
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y)

theorem exists_actual_backgroundGradient_family (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (K : Set (Space (n + 2))) (hK : IsCompact K) :
    ∃ (F : (Space (n + 2) × ℝ) × ℝ → Space (n + 2)) (ε : ℝ),
      ContDiff ℝ ∞ F ∧ IsFastPeriodicFamily (flattenFastPeriod p) F ∧
      0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      (∀ y : Space (n + 2), ∀ s : ℝ, ‖F ((y, s), 0)‖ = 1) ∧
      (∀ h : ℝ, |h| ≤ ε → ∀ y ∈ K, ∀ s : ℝ, (1 / 4 : ℝ) < ‖F ((y, s), h)‖) ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        F ((y, y 1 / h), h) = actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall y := by
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
  have hQ : ContDiff ℝ ∞ Q := normalizedGradientFamily_contDiff 0 1 ell theta _
    C.ell_smooth C.theta_smooth (finiteProfileFamily_contDiff p hp v hv M)
  have hQp : IsFastPeriodicFamily (profilePeriod p) Q :=
    normalizedGradientFamily_periodic 0 1 (profilePeriod p) ell theta _
      (finiteProfileFamily_periodic p hp v hvp M)
  let σ : ((Space (n + 2) × ℝ) × ℝ) → ℝ := fun z => flattenInverse p z.1.2
  let Φ : ((Space (n + 2) × ℝ) × ℝ) → Space (n + 2) := fun z =>
    Q ((euclideanAverageInverseCLM n p z.1.1 + z.2 • R z, σ z), z.2)
  let F : ((Space (n + 2) × ℝ) × ℝ) → Space (n + 2) := fun z =>
    (phaseRadius p hp (σ z))⁻¹ • Φ z
  have hσ : ContDiff ℝ ∞ σ := (flattenInverse_contDiff p).comp contDiff_fst.snd
  have hslow : ContDiff ℝ ∞ (fun z : (Space (n + 2) × ℝ) × ℝ =>
      euclideanAverageInverseCLM n p z.1.1 + z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add (contDiff_snd.smul hR)
  have hΦ : ContDiff ℝ ∞ Φ := by
    convert! hQ.comp ((hslow.prodMk hσ).prodMk contDiff_snd) using 1
  have hRad : ContDiff ℝ ∞ (fun z => (phaseRadius p hp (σ z))⁻¹) :=
    ((phaseRadius_contDiff p hp).comp hσ).inv (fun z => (phaseRadius_pos p hp _).ne')
  have hF : ContDiff ℝ ∞ F := hRad.smul hΦ
  have hFp : IsFastPeriodicFamily (flattenFastPeriod p) F := by
    intro h y s
    have hRvalue : R ((y, s + flattenFastPeriod p), h) = R ((y, s), h) := hRp h y s
    have hRadvalue : phaseRadius p hp (flattenInverse p (s + flattenFastPeriod p)) =
        phaseRadius p hp (flattenInverse p s) := by
      rw [flattenInverse_period_shift p hp]
      exact phaseRadius_periodic p hp _
    change (phaseRadius p hp (flattenInverse p (s + flattenFastPeriod p)))⁻¹ •
      Q ((euclideanAverageInverseCLM n p y + h • R ((y, s + flattenFastPeriod p), h),
        flattenInverse p (s + flattenFastPeriod p)), h) = _
    rw [hRvalue, hRadvalue, flattenInverse_period_shift p hp]
    exact congrArg (fun q : Space (n + 2) => (phaseRadius p hp (flattenInverse p s))⁻¹ • q)
      (hQp h _ _)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hi := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hi
  have hFzero (y : Space (n + 2)) (s : ℝ) :
      F ((y, s), 0) = (phaseRadius p hp (flattenInverse p s))⁻¹ •
        euclideanWaveVector p hp 0 1 (flattenInverse p s) := by
    dsimp only [F, Φ, σ, Q]
    rw [normalizedGradientFamily_zero_of_leading p hp 0 1 ell theta _
      (finiteProfileFamily_at_zero p hp v M)]
  have hnorm0 (y : Space (n + 2)) (s : ℝ) : ‖F ((y, s), 0)‖ = 1 := by
    rw [hFzero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (phaseRadius_pos p hp _)), euclideanWaveVector_norm p hp 0 1 h01]
    exact inv_mul_cancel₀ (phaseRadius_pos p hp _).ne'
  obtain ⟨η, hη, hnonzero⟩ := PeriodicBounds.exists_uniform_nonvanishing K hK
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp) F hF.continuous
    (fun h y _ => hFp h y) (1 / 4) (by norm_num) (by intro y hy s; rw [hnorm0]; norm_num)
  let ε : ℝ := min δ (η / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hη)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεη : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨F, ε, hF, hFp, hε, hεδ.trans_lt hδR, hεδ.trans (min_le_left _ _), hnorm0, ?_, ?_⟩
  · intro h hh y hy s
    exact hnonzero y hy s h (hh.trans_lt hεη)
  · intro h hh hhε hsmall y hy
    have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rw [abs_of_pos hh]; exact hhε.trans hεδ)⟩
    have hinv := correctedFlattenInverse_decomposition n p hp ell theta C h hh.ne' hsmall y
    rw [← hReq (y, h) hyV (y 1 / h)] at hinv
    change (phaseRadius p hp (flattenInverse p (y 1 / h)))⁻¹ •
      Q ((euclideanAverageInverseCLM n p y + h • R ((y, y 1 / h), h), flattenInverse p (y 1 / h)), h) = _
    rw [← hinv]
    exact (pulled_normalized_gradient_identity n p hp ell theta C v hv M h hh.ne' hsmall y).symm

end WeightedCalderon.Profile
