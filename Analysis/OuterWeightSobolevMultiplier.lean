module

public import PulledFamilySobolevMultiplier
public import ResidualDenominatorFamily

/-!
# The actual transformed flux weight as a uniform Sobolev multiplier

The literal factor exp(c∘X_h)/det DF_h(X_h) is derived from the genuine
Jacobian, not supplied as bounded coefficient data. A true smooth strip
localization of its inverse determinant and the true inverse-coordinate
pullback produce actual W^{k,∞} coefficients after y=hY, uniformly in h.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

theorem exists_actual_outerWeight_wholeTopSobolev (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (χ : Space (n + 2) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
        ∃ B : WkpSpaceOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2))),
          (∀ a : DerivIndex (n + 2) k,
            ((B : WkpAmbientOn (n + 2) k (⊤ : ℝ≥0∞) (Set.univ : Set (Space (n + 2)))) a :
              Space (n + 2) → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList
                (fun Y => χ (h • Y) *
                  (Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))) /
                    (fderiv ℝ (correctedFlatten n p hp h ell theta)
                      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))).det))) ∧
          ‖B‖ ≤ D := by
  obtain ⟨H, δ, hδ, hδR, hδ1, hH, hHp, hHvalue⟩ :=
    exists_smooth_residualDenominator_family p hp ell theta C
  let A : (Space (n + 2) × ℝ) × ℝ → ℝ := fun z =>
    Real.exp (c z.1.1) * kappa p * phaseRadius p hp z.1.2 ^ (p - 1) * H z
  have hRad : ContDiff ℝ ∞ (fun z : (Space (n + 2) × ℝ) × ℝ =>
      phaseRadius p hp z.1.2 ^ (p - 1)) :=
    ((phaseRadius_contDiff p hp).comp contDiff_fst.snd).rpow_const_of_ne
      (fun z => (phaseRadius_pos p hp _).ne')
  have hA : ContDiff ℝ ∞ A :=
    ((((hc.comp contDiff_fst.fst).exp).mul contDiff_const).mul hRad).mul hH
  have hAp : IsFastPeriodicFamily (profilePeriod p) A := by
    intro h y s
    have hHper : H ((y, s + profilePeriod p), h) = H ((y, s), h) := hHp h y s
    change Real.exp (c y) * kappa p * phaseRadius p hp (s + profilePeriod p) ^ (p - 1) *
      H ((y, s + profilePeriod p), h) = _
    rw [phaseRadius_periodic p hp s, hHper]
  obtain ⟨η, hη, hηR, hη1, hbound⟩ :=
    exists_actual_inverseComposed_wholeTopSobolev p hp ell theta C A hA hAp χ hχ hχc
  let ε : ℝ := min η δ
  refine ⟨ε, lt_min hη hδ, (min_le_left _ _).trans_lt hηR,
    (min_le_left _ _).trans hη1, fun k => ?_⟩
  obtain ⟨D, hD, hB⟩ := hbound k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨B, hrows, hnorm⟩ := hB h hh (hhε.trans (min_le_left _ _)) hsmall
  have hfun : (fun Y => χ (h • Y) * A
      ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y),
        flattenInverse p ((h • Y) 1 / h)), h)) =
      fun Y => χ (h • Y) *
        (Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))) /
          (fderiv ℝ (correctedFlatten n p hp h ell theta)
            (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))).det) := by
    funext Y
    dsimp only [A]
    rw [hHvalue h hh (hhε.trans (min_le_right _ _)) hsmall (h • Y)]
    have hκ : kappa p ≠ 0 := (kappa_pos p hp).ne'
    have hR : phaseRadius p hp (flattenInverse p ((h • Y) 1 / h)) ^ (p - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (phaseRadius_pos p hp _) _).ne'
    have hJ : (fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))).det ≠ 0 :=
      (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall _).ne'
    field_simp [hκ, hR, hJ]
    <;> ring
  refine ⟨B, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

end WeightedCalderon.Profile
