module
public import ExteriorReducedSource
/-! Common exterior sources from equality of the actual minimized interior
quadratic energies. This uses polarization and the constructed coercive inverse.
It does not assume equality of source operators or a minimizer certificate.
It is a Hilbert reduction used in manuscript Theorem4.2; the physical
collar, trace, lift and boundary-measure realization are separate.
Reuse: Mathlib projection/Lax-Milgram and PDEAtlas solveCLM (Apache-2.0).
New proofs: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
variable {X Y₁ Y₂ : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]
variable (M₁ : Submodule ℝ Y₁) [CompleteSpace M₁] (L₁ : X →L[ℝ] Y₁)
variable (M₂ : Submodule ℝ Y₂) [CompleteSpace M₂] (L₂ : X →L[ℝ] Y₂)

theorem reduced_inner_eq_of_minimum_energy_eq
    (hQ : ∀ x : X, ‖residualLift M₁ L₁ x‖^2 = ‖residualLift M₂ L₂ x‖^2)
    (x w : X) :
    ⟪residualLift M₁ L₁ x,residualLift M₁ L₁ w⟫_ℝ =
      ⟪residualLift M₂ L₂ x,residualLift M₂ L₂ w⟫_ℝ := by
  have h := hQ (x+w)
  simp only [map_add,norm_add_sq_real] at h
  linarith [hQ x,hQ w]

theorem reducedForm_eq_of_minimum_energy_eq
    (hQ : ∀ x : X, ‖residualLift M₁ L₁ x‖^2 = ‖residualLift M₂ L₂ x‖^2) :
    reducedForm M₁ L₁ = reducedForm M₂ L₂ := by
  ext x w
  simp only [reducedForm_apply,reduced_inner_eq_of_minimum_energy_eq M₁ L₁ M₂ L₂ hQ]

variable [CompleteSpace X]

theorem reducedSource_eq_of_minimum_energy_eq
    (hQ : ∀ x : X, ‖residualLift M₁ L₁ x‖^2 = ‖residualLift M₂ L₂ x‖^2) :
    reducedSource M₁ L₁ = reducedSource M₂ L₂ := by
  have hB := reducedForm_eq_of_minimum_energy_eq M₁ L₁ M₂ L₂ hQ
  ext ell
  symm
  apply reducedSource_unique M₁ L₁ ell
  intro w
  rw [hB]
  exact reducedSource_equation M₂ L₂ ell w

theorem reducedSource_lift_independence
    (Lhat : X →L[ℝ] Y₁) (h : ∀ x : X, L₁ x-Lhat x ∈ M₁) :
    reducedSource M₁ L₁ = reducedSource M₁ Lhat := by
  apply reducedSource_eq_of_minimum_energy_eq
  intro x
  simp only [residualLift_apply,
    interior_energy_lift_independence M₁ (L₁ x) (Lhat x) (h x)]

end WeightedCalderon.ExteriorHilbert
end
