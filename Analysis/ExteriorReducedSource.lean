module
public import ExteriorInteriorEnergyProjection
public import PDE.Analysis.Variational.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.LinearMap
/-! Exact reduced exterior source construction for the common-collar energy.
The closed interior subspace and bounded lift are actual linear spaces/maps;
no minimizer, Riesz solution, or equality of exterior solutions is an input.
This is the Hilbert reduction of manuscript Theorem4.2, not its physical
collar/trace construction. Reuse: Mathlib Hilbert projection and Lax-Milgram
(Apache-2.0), PDEAtlas variational solveCLM (Apache-2.0).
New assembly: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : X →L[ℝ] Y)

def residualLift : X →L[ℝ] Y :=
  (ContinuousLinearMap.id ℝ Y - M.starProjection).comp L

@[simp] theorem residualLift_apply (x : X) :
    residualLift M L x = L x - M.starProjection (L x) := rfl

def reducedForm : X →L[ℝ] X →L[ℝ] ℝ :=
  innerSL ℝ + (innerSL ℝ).bilinearComp (residualLift M L) (residualLift M L)

@[simp] theorem reducedForm_apply (x w : X) :
    reducedForm M L x w =
      ⟪x,w⟫_ℝ + ⟪residualLift M L x,residualLift M L w⟫_ℝ := rfl

theorem reducedForm_symmetric (x w : X) :
    reducedForm M L x w = reducedForm M L w x := by
  simp only [reducedForm_apply,real_inner_comm]

theorem reducedForm_diagonal (x : X) :
    reducedForm M L x x = ‖x‖^2 + ‖residualLift M L x‖^2 := by
  simp only [reducedForm_apply,real_inner_self_eq_norm_sq]

theorem reducedForm_coercive : IsCoercive (reducedForm M L) := by
  refine ⟨1,by norm_num,?_⟩
  intro x
  rw [reducedForm_diagonal]
  nlinarith [sq_nonneg ‖residualLift M L x‖]

variable [CompleteSpace X]

def reducedSource : StrongDual ℝ X →L[ℝ] X :=
  PDE.Analysis.Variational.solveCLM (reducedForm M L) (reducedForm_coercive M L)

theorem reducedSource_equation (ell : StrongDual ℝ X) (w : X) :
    reducedForm M L (reducedSource M L ell) w = ell w := by
  exact PDE.Analysis.Variational.solve.isWeakSolution
    (reducedForm M L) (reducedForm_coercive M L) ell w

theorem reducedSource_unique (ell : StrongDual ℝ X) (u : X)
    (hu : ∀ w : X, reducedForm M L u w = ell w) :
    u = reducedSource M L ell := by
  exact PDE.Analysis.Variational.IsWeakSolution.unique
    (reducedForm M L) (reducedForm_coercive M L) ell hu
    (reducedSource_equation M L ell)

theorem reducedSource_norm_le_one :
    ‖reducedSource M L‖ ≤ 1 := by
  simpa only [reducedSource,inv_one] using
    (PDE.Analysis.Variational.solveCLM.norm_le
      (reducedForm M L) (reducedForm_coercive M L) 1 (by norm_num)
      (by intro x; rw [reducedForm_diagonal]; nlinarith [sq_nonneg ‖residualLift M L x‖]))

end WeightedCalderon.ExteriorHilbert
end
