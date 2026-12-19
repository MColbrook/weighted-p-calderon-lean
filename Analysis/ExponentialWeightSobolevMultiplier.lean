module

public import PulledFamilySobolevMultiplier

/-!
# The actual positive nonlinear normalization as a uniform Sobolev multiplier

The literal inverse factor (κ exp(c∘X_h))⁻¹ is constructed in W^{k,∞}
after the compact cutoff and exact rescaling. Its norm is uniform in h;
positivity of the uncut normalization follows from the actual κ and weight.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n : ℕ}

theorem actual_inverseNormalization_pos (p : ℝ) (hp : 1 < p)
    (c : Space (n + 2) → ℝ) (x : Space (n + 2)) :
    0 < (kappa p * Real.exp (c x))⁻¹ :=
  inv_pos.mpr (mul_pos (kappa_pos p hp) (Real.exp_pos _))

theorem exists_actual_inverseNormalization_wholeTopSobolev (p : ℝ) (hp : 1 < p)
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
                  (kappa p * Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
                    (h • Y))))⁻¹)) ∧
          ‖B‖ ≤ D := by
  let A : (Space (n + 2) × ℝ) × ℝ → ℝ := fun z => (kappa p)⁻¹ * Real.exp (-c z.1.1)
  have hκ : ContDiff ℝ ∞ (fun _ : (Space (n + 2) × ℝ) × ℝ => (kappa p)⁻¹) := contDiff_const
  have hA : ContDiff ℝ ∞ A := hκ.mul (hc.comp contDiff_fst.fst).neg.exp
  have hAp : IsFastPeriodicFamily (profilePeriod p) A := by intro h y s; rfl
  obtain ⟨ε, hε, hεR, hε1, hbound⟩ :=
    exists_actual_inverseComposed_wholeTopSobolev p hp ell theta C A hA hAp χ hχ hχc
  refine ⟨ε, hε, hεR, hε1, fun k => ?_⟩
  obtain ⟨D, hD, hB⟩ := hbound k
  refine ⟨D, hD, fun h hh hhε hsmall => ?_⟩
  obtain ⟨B, hrows, hnorm⟩ := hB h hh hhε hsmall
  have hfun : (fun Y => χ (h • Y) * A
      ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y),
        flattenInverse p ((h • Y) 1 / h)), h)) =
      fun Y => χ (h • Y) *
        (kappa p * Real.exp (c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall (h • Y))))⁻¹ := by
    funext Y
    simp only [A, Real.exp_neg, mul_inv_rev]
    ring
  refine ⟨B, ?_, hnorm⟩
  intro a
  simpa only [hfun] using hrows a

end WeightedCalderon.Profile
