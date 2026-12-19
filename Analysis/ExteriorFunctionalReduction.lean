module
public import ExteriorReducedSource
/-! Exact functional reduction, with the minimizer constructed from the reduced
Lax-Milgram operator, for the Hilbert part of manuscript (4.2).
No minimizer, boundary quadratic-form identity, or equality of source solutions
is assumed. Physical trace/lift/interface realization remains separate.
Reuse: Mathlib Hilbert projection and PDEAtlas solveCLM, Apache-2.0.
New proofs: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (M : Submodule ℝ Y) [CompleteSpace M] (L : X →L[ℝ] Y)

def extendedFunctional (ell : StrongDual ℝ X) (x : X) (m : M) : ℝ :=
  ‖x‖^2 + ‖L x+(m:Y)‖^2 - 2*ell x

def minimizingInteriorState (x : X) : M :=
  -M.orthogonalProjectionOnto (L x)

theorem minimizingInteriorState_residual (x : X) :
    L x+(minimizingInteriorState M L x:Y) = residualLift M L x := by
  simp only [minimizingInteriorState,Submodule.coe_neg,
    Submodule.coe_orthogonalProjectionOnto_apply,residualLift_apply,sub_eq_add_neg]

theorem extendedFunctional_exact_defect (ell : StrongDual ℝ X) (x : X) (m : M) :
    extendedFunctional M L ell x m -
      extendedFunctional M L ell (reducedSource M L ell)
        (minimizingInteriorState M L (reducedSource M L ell)) =
      ‖x-reducedSource M L ell‖^2 +
      ‖residualLift M L (x-reducedSource M L ell)‖^2 +
      ‖M.starProjection (L x)+(m:Y)‖^2 := by
  let u := reducedSource M L ell
  have hu := reducedSource_equation M L ell (x-u)
  change reducedForm M L u (x-u) = ell (x-u) at hu
  simp only [reducedForm_apply,map_sub,inner_sub_right,
    real_inner_self_eq_norm_sq] at hu
  rw [real_inner_comm x u,real_inner_comm (residualLift M L x) (residualLift M L u)] at hu
  unfold extendedFunctional
  rw [minimizingInteriorState_residual,
    interior_energy_orthogonal_decomposition M (L x) m]
  change ‖x‖^2+(‖residualLift M L x‖^2+‖M.starProjection (L x)+(m:Y)‖^2)-2*ell x-
    (‖u‖^2+‖residualLift M L u‖^2-2*ell u) = _
  simp only [map_sub,norm_sub_sq_real]
  linarith

theorem extendedFunctional_minimum_le (ell : StrongDual ℝ X) (x : X) (m : M) :
    extendedFunctional M L ell (reducedSource M L ell)
        (minimizingInteriorState M L (reducedSource M L ell)) ≤
      extendedFunctional M L ell x m := by
  have h := extendedFunctional_exact_defect M L ell x m
  nlinarith [sq_nonneg ‖x-reducedSource M L ell‖,
    sq_nonneg ‖residualLift M L (x-reducedSource M L ell)‖,
    sq_nonneg ‖M.starProjection (L x)+(m:Y)‖]

theorem extendedFunctional_minimum_eq_iff (ell : StrongDual ℝ X) (x : X) (m : M) :
    extendedFunctional M L ell x m =
      extendedFunctional M L ell (reducedSource M L ell)
        (minimizingInteriorState M L (reducedSource M L ell)) ↔
      x=reducedSource M L ell ∧
      m=minimizingInteriorState M L (reducedSource M L ell) := by
  constructor
  · intro he
    have hd := extendedFunctional_exact_defect M L ell x m
    rw [he,sub_self] at hd
    have hn : ‖x-reducedSource M L ell‖^2=0 := by
      nlinarith [sq_nonneg ‖x-reducedSource M L ell‖,
        sq_nonneg ‖residualLift M L (x-reducedSource M L ell)‖,
        sq_nonneg ‖M.starProjection (L x)+(m:Y)‖]
    have hx : x=reducedSource M L ell :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
    refine ⟨hx,?_⟩
    subst x
    have hi : ‖L (reducedSource M L ell)+(m:Y)‖^2 =
        ‖L (reducedSource M L ell)-M.starProjection (L (reducedSource M L ell))‖^2 := by
      unfold extendedFunctional at he
      rw [minimizingInteriorState_residual,residualLift_apply] at he
      linarith
    exact (interior_energy_minimum_eq_iff M _ m).mp hi
  · rintro ⟨rfl,rfl⟩
    rfl

theorem extendedFunctional_exists_unique_minimizer (ell : StrongDual ℝ X) :
    ∃! state : X × M, ∀ other : X × M,
      extendedFunctional M L ell state.1 state.2 ≤
        extendedFunctional M L ell other.1 other.2 := by
  let best : X × M :=
    (reducedSource M L ell,minimizingInteriorState M L (reducedSource M L ell))
  refine ⟨best,?_,?_⟩
  · intro other
    exact extendedFunctional_minimum_le M L ell other.1 other.2
  · intro state hs
    have he : extendedFunctional M L ell state.1 state.2 =
        extendedFunctional M L ell best.1 best.2 :=
      le_antisymm (hs best) (extendedFunctional_minimum_le M L ell state.1 state.2)
    have hp := (extendedFunctional_minimum_eq_iff M L ell state.1 state.2).mp he
    exact Prod.ext hp.1 hp.2

end WeightedCalderon.ExteriorHilbert
end
