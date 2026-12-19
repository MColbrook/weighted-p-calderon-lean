module
public import ExteriorCommonReducedSources

/-! Common-exterior elimination with the LITERAL common bounded coercive
exterior form B. It is not replaced by the inherited reference inner
product. The genuine complete interior subspace/projection is unchanged.
PDEAtlas solveCLM constructs the reduced source. Equality of actual
minimum interior energies gives equality of the exterior source maps.
Codex AI, adapting and reusing Root's reviewed
ExteriorReducedSource / ExteriorCommonReducedSources and pinned
Mathlib projection and PDEAtlas Lax-Milgram (Apache-2.0). -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (B : X →L[ℝ] X →L[ℝ] ℝ)
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : X →L[ℝ] Y)

def coerciveReducedForm : X →L[ℝ] X →L[ℝ] ℝ :=
  let Q : X →L[ℝ] X →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (residualLift M L) (residualLift M L)
  B + Q

theorem coerciveReducedForm_apply (x w : X) :
    coerciveReducedForm B M L x w =
      B x w + ⟪residualLift M L x,residualLift M L w⟫_ℝ := rfl

theorem coerciveReducedForm_symmetric
    (hB : ∀ x w : X,B x w=B w x) (x w : X) :
    coerciveReducedForm B M L x w=coerciveReducedForm B M L w x := by
  simp only [coerciveReducedForm_apply,hB x w,real_inner_comm]

theorem coerciveReducedForm_coercive (hB : IsCoercive B) :
    IsCoercive (coerciveReducedForm B M L) := by
  obtain ⟨c,hc,hB⟩ := hB
  refine ⟨c,hc,?_⟩
  intro x
  rw [coerciveReducedForm_apply,real_inner_self_eq_norm_sq]
  exact (hB x).trans (le_add_of_nonneg_right (sq_nonneg _))

variable [CompleteSpace X]

def coerciveReducedSource (hB : IsCoercive B) : StrongDual ℝ X →L[ℝ] X :=
  PDE.Analysis.Variational.solveCLM (coerciveReducedForm B M L)
    (coerciveReducedForm_coercive B M L hB)

theorem coerciveReducedSource_equation
    (hB : IsCoercive B) (ell : StrongDual ℝ X) (w : X) :
    coerciveReducedForm B M L (coerciveReducedSource B M L hB ell) w=ell w :=
  PDE.Analysis.Variational.solve.isWeakSolution
    (coerciveReducedForm B M L) (coerciveReducedForm_coercive B M L hB) ell w

theorem coerciveReducedSource_unique
    (hB : IsCoercive B) (ell : StrongDual ℝ X) (u : X)
    (hu : ∀ w,coerciveReducedForm B M L u w=ell w) :
    u=coerciveReducedSource B M L hB ell :=
  PDE.Analysis.Variational.IsWeakSolution.unique
    (coerciveReducedForm B M L) (coerciveReducedForm_coercive B M L hB) ell hu
    (coerciveReducedSource_equation B M L hB ell)

variable {Y₁ Y₂ : Type*}
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]
variable (M₁ : Submodule ℝ Y₁) [CompleteSpace M₁] (L₁ : X →L[ℝ] Y₁)
variable (M₂ : Submodule ℝ Y₂) [CompleteSpace M₂] (L₂ : X →L[ℝ] Y₂)

theorem coerciveReducedForm_eq_of_minimum_energy_eq
    (hQ : ∀ x : X,‖residualLift M₁ L₁ x‖^2=‖residualLift M₂ L₂ x‖^2) :
    coerciveReducedForm B M₁ L₁=coerciveReducedForm B M₂ L₂ := by
  ext x w
  simp only [coerciveReducedForm_apply,
    reduced_inner_eq_of_minimum_energy_eq M₁ L₁ M₂ L₂ hQ]

theorem coerciveReducedSource_eq_of_minimum_energy_eq
    (hB : IsCoercive B)
    (hQ : ∀ x : X,‖residualLift M₁ L₁ x‖^2=‖residualLift M₂ L₂ x‖^2) :
    coerciveReducedSource B M₁ L₁ hB=coerciveReducedSource B M₂ L₂ hB := by
  have hForm := coerciveReducedForm_eq_of_minimum_energy_eq B M₁ L₁ M₂ L₂ hQ
  ext ell
  symm
  apply coerciveReducedSource_unique B M₁ L₁ hB ell
  intro w
  rw [hForm]
  exact coerciveReducedSource_equation B M₂ L₂ hB ell w

end WeightedCalderon.ExteriorHilbert
