module

public import LinearizedFluxCoordinates

/-!
# The actual constructed linear operator is the nonlinear first variation

No noncriticality or coefficient bridge is assumed. The actual compact
finite-ansatz noncriticality supplies the nonzero point needed by the
true flux derivative, and the actual coordinate Jacobian is used.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def actualTransformedNonlinearScalar (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (f : Space (n + 2) → ℝ) : Space (n + 2) → ℝ :=
  let X := correctedFlattenInverse n p hp ell theta C h hh hsmall
  let A := fun y => fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)
  transformedNonlinearScalar (kappa p) p h 0 (fun y => Real.exp (c (X y)))
    (fun y => (A y).det) A f

theorem exists_actual_nonlinear_firstVariation (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε →
      ∀ hsmall : |h| < C.radius, ∀ g : Space (n + 2) → ℝ, ContDiff ℝ ∞ g → ∀ y ∈ K,
        HasDerivAt (fun t => actualTransformedNonlinearScalar p hp ell theta C c h hh.ne' hsmall
          (fun z => actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall z + t * g z) y)
          (actualTransformedLinearizedScalar p hp ell theta C v M c h hh.ne' hsmall g y) 0 := by
  obtain ⟨ε, hε, hεR, hnonzero⟩ :=
    pulled_normalizedGradient_uniform_nonvanishing n p hp ell theta C v hv hvp M K hK
  refine ⟨ε, hε, hεR, ?_⟩
  intro h hh hhε hsmall g hg y hy
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall
  let A := fun z => fderiv ℝ (correctedFlatten n p hp h ell theta) (X z)
  let γ := fun z => Real.exp (c (X z))
  let j := fun z => (A z).det
  let f := actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh.ne' hsmall
  have hF : ContDiff ℝ ∞ (correctedFlatten n p hp h ell theta) :=
    correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hA : ContDiff ℝ ∞ A := (hF.fderiv_right (by simp)).comp hX
  have hγ : ContDiff ℝ ∞ γ := (hc.comp hX).exp
  have hj : ContDiff ℝ ∞ j := contDiff_endomorphism_det n A hA
  have hf : ContDiff ℝ ∞ f := actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh.ne' hsmall
  have hjne : j y ≠ 0 := (correctedFlatten_det_pos n p hp ell theta C h hh.ne' hsmall (X y)).ne'
  have hQne : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
      ((X y, flattenInverse p (y 1 / h)), h) ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_trans (profileCutoffRadius_pos p) (hnonzero h hh hhε hsmall y hy)))
  have hne : (A y).adjoint (relativeGradient 0 h f y) ≠ 0 := by
    change (fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)).adjoint
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y) ≠ 0
    rw [pulled_normalized_gradient_identity n p hp ell theta C v hv M h hh.ne' hsmall y]
    exact smul_ne_zero (inv_ne_zero (phaseRadius_pos p hp _).ne') hQne
  have hvar := hasDerivAt_transformedNonlinearScalar_variation (kappa p) p h 0
    γ j hγ hj A hA f g hf hg y hjne hne
  have hvalue := actualTransformedLinearizedScalar_eq_flux p hp ell theta C v M c h hh.ne' hsmall g y
  dsimp only at hvalue
  rw [hvalue]
  exact hvar

end

end WeightedCalderon.Profile
