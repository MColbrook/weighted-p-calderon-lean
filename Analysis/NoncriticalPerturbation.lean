module

public import ActualBackgroundGradientFamily
public import TransformedFluxRemainder
public import WeakPiolaC1Amplitude

/-!
# Noncriticality of the actual original wave after a C¹ amplitude perturbation

The uniform lower bound for the true finite-ansatz background survives a
small actual transformed gradient perturbation. The conclusion concerns
Mathlib's true gradient of the actual exponential wave in the original
coordinates. This supplies the final noncriticality identification after
the Sobolev fixed point gives the stated small gradient bound.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff

variable {n : ℕ}

theorem exists_actual_noncritical_C1_perturbation_radius (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (K : Set (Space (n + 2))) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hsmall : |h| < C.radius,
      ∀ g : Space (n + 2) → ℝ, ContDiff ℝ 1 g →
      (∀ y ∈ K, ‖(fderiv ℝ (correctedFlatten n p hp h ell theta)
          (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)).adjoint
            (relativeGradient 0 h g y)‖ ≤ (1 / 8 : ℝ)) →
      ∀ y ∈ K,
        waveAmplitude h 0 y / 8 <
          ‖gradient (actualComposedRelativeWave p hp ell theta h
            (fun z => actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall z + g z))
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y)‖ := by
  obtain ⟨F, ε, hF, hFp, hε, hεR, hε1, hzero, hlower, hvalue⟩ :=
    exists_actual_backgroundGradient_family p hp ell theta C v hv hvp M K hK
  refine ⟨ε, hε, hεR, hε1, fun h hh hhε hsmall g hg hsmallg y hy => ?_⟩
  let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
  let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
  let a := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall
  let Q := actualTransformedBackgroundGradient p hp ell theta C v M h hh.ne' hsmall y
  let W := J.adjoint (relativeGradient 0 h g y)
  have hQ : (1 / 4 : ℝ) < ‖Q‖ := by
    dsimp only [Q]
    rw [← hvalue h hh hhε hsmall y hy]
    exact hlower h (by rwa [abs_of_pos hh]) y hy _
  have hW : ‖W‖ ≤ (1 / 8 : ℝ) := hsmallg y hy
  have hsum : (1 / 8 : ℝ) < ‖Q + W‖ := by
    have htri : ‖Q‖ ≤ ‖Q + W‖ + ‖W‖ := by
      calc
        ‖Q‖ = ‖(Q + W) - W‖ := by congr 1; module
        _ ≤ ‖Q + W‖ + ‖W‖ := norm_sub_le _ _
    linarith
  have ha : ContDiff ℝ ∞ a := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hsmall
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hda : Differentiable ℝ a := ha.differentiable (by simp)
  have hFdiff := (correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth).differentiable (by simp)
  have hgrad := gradient_composedRelativeWave h hh.ne' 0 (correctedFlatten n p hp h ell theta)
    (fun z => a z + g z) x (hFdiff x) ((hda _).add (hdg _))
  rw [correctedFlatten_right_inverse n p hp ell theta C h hh.ne' hsmall y] at hgrad
  have hrelative := relativeGradient_add_const_mul_of_differentiableAt h 0 a g 1 y (hda y) (hdg y)
  simp only [one_mul, one_smul] at hrelative
  rw [hrelative, map_add] at hgrad
  change gradient (actualComposedRelativeWave p hp ell theta h (fun z => a z + g z)) x =
    waveAmplitude h 0 y • (Q + W) at hgrad
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (waveAmplitude_pos h hh 0 y)]
  have hpos := waveAmplitude_pos h hh 0 y
  nlinarith [mul_lt_mul_of_pos_left hsum hpos]

end WeightedCalderon.Profile
