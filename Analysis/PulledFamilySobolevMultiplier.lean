module

public import PeriodicSobolevMultiplier
public import CorrectedJacobianFamily

/-!
# Actual uniform Sobolev multipliers after the genuine corrected inverse map

A smooth periodic source coefficient is pulled back by the actual inverse
coordinates, multiplied by a fixed compact target cutoff, and dilated by
 y=hY. The result is a genuine W^{k,∞} coefficient with a norm bound independent
of h. The Jacobian-entry theorem instantiates this with the true Fréchet
Jacobian, so no prescribed matrix or derivative estimate is assumed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

theorem exists_actual_inverseComposed_wholeTopSobolev (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (A : (Space (n + 2) × ℝ) × ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hAp : IsFastPeriodicFamily (profilePeriod p) A)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ B : WkpSpaceOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) k,
            ((B : WkpAmbientOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList
                (fun Y => χ (h • Y) * A
                  ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y),
                    flattenInverse p ((h • Y) 1 / h)), h))) ∧
          ‖B‖ ≤ D := by
  let ε : ℝ := min 1 (C.radius / 2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos C.radius_pos)
  have hεR : ε < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C ε hεR (tsupport χ) hχc
  let Φ := inverseComposedParametricFamily n p R A
  have hΦ : ContDiff ℝ ∞ Φ := inverseComposedParametricFamily_contDiff n p R A hR hA
  have hΦp : IsFastPeriodicFamily (flattenFastPeriod p) Φ :=
    inverseComposedParametricFamily_periodic n p hp R A hRp hAp
  refine ⟨ε, hε, hεR, hε1, fun k => ?_⟩
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rescaled_compactPeriodic_wholeTopSobolev
    1 χ hχ hχc Φ hΦ (flattenFastPeriod p) (flattenFastPeriod_pos p hp) hΦp k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨B, hrows, hnorm⟩ := hbound h hh (hhε.trans hε1)
  have hfun : rescaledCompactPeriodicFunction 1 χ Φ h =
      fun Y => χ (h • Y) * A
        ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y),
          flattenInverse p ((h • Y) 1 / h)), h) := by
    rw [rescaledCompactPeriodicFunction_eq 1 χ Φ h hh.ne']
    funext Y
    change χ (h • Y) * phaseFamilyPullback 1 (fun _ => 0) Φ h (h • Y) = _
    by_cases hz : χ (h • Y) = 0
    · simp only [hz, zero_mul]
    · have hyV : (h • Y, h) ∈ V := hKV ⟨subset_tsupport χ hz, abs_le.mp (by rwa [abs_of_pos hh])⟩
      have hlocal := (inverseComposedParametricFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
        R V hV hReq A (h • Y) hyV).eq_of_nhds
      rw [← hlocal]
  refine ⟨B, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

theorem exists_actual_Jacobian_entry_wholeTopSobolev (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (i j : Fin (n + 2))
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ B : WkpSpaceOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) k,
            ((B : WkpAmbientOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList
                (fun Y => χ (h • Y) * fderiv ℝ (correctedFlatten n p hp h ell theta)
                  (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))
                  (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i)) ∧
          ‖B‖ ≤ D := by
  obtain ⟨ε, hε, hεR, hε1, hbound⟩ := exists_actual_inverseComposed_wholeTopSobolev p hp ell theta C
    (correctedJacobianEntryFamily n p hp ell theta i j)
    (correctedJacobianEntryFamily_contDiff n p hp ell theta C.ell_smooth C.theta_smooth i j)
    (correctedJacobianEntryFamily_periodic n p hp ell theta i j) χ hχ hχc
  refine ⟨ε, hε, hεR, hε1, fun k => ?_⟩
  obtain ⟨D, hD, hB⟩ := hbound k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨B, hrows, hnorm⟩ := hB h hh hhε hsmall
  have hfun : (fun Y => χ (h • Y) * correctedJacobianEntryFamily n p hp ell theta i j
      ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y),
        flattenInverse p ((h • Y) 1 / h)), h)) =
      fun Y => χ (h • Y) * fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))
        (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i := by
    funext Y
    rw [pulledJacobian_eq_family]
    rfl
  refine ⟨B, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

end WeightedCalderon.Profile
