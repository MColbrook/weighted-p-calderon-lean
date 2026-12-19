module
public import HilbertBoundaryForm
import Mathlib.Tactic.Linarith
/-! Literal equality of the bounded boundary QUADRATIC forms is enough:
real polarization derives equality of the complete bounded bilinear operators
on ANY normed trace space. No Hilbert structure on the trace space, no
smooth-only test class and no preassumed off-diagonal equality.
Codex AI; attributed actual projected boundary
form symmetry and Mathlib linearity/real arithmetic reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HilbertBoundary
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {Z H1 H2 : Type*}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup H1] [InnerProductSpace ℝ H1] [CompleteSpace H1]
variable [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]

theorem actual_projected_boundary_forms_eq_of_quadratic_eq
    (M1 : ClosedSubmodule ℝ H1) (K1 : Z →L[ℝ] H1)
    (M2 : ClosedSubmodule ℝ H2) (K2 : Z →L[ℝ] H2)
    (hQ : ∀ q : Z,projectedBoundaryForm M1 K1 q q=
      projectedBoundaryForm M2 K2 q q) :
    projectedBoundaryForm M1 K1=projectedBoundaryForm M2 K2 := by
  have hS1 (x y : Z) : projectedBoundaryForm M1 K1 x y=
      projectedBoundaryForm M1 K1 y x :=
    boundaryForm_symmetric ((HilbertAffine.residualProjection M1).comp K1) x y
  have hS2 (x y : Z) : projectedBoundaryForm M2 K2 x y=
      projectedBoundaryForm M2 K2 y x :=
    boundaryForm_symmetric ((HilbertAffine.residualProjection M2).comp K2) x y
  ext x y
  have h := hQ (x+y)
  simp only [map_add,ContinuousLinearMap.add_apply] at h
  rw [hS1 y x,hS2 y x] at h
  linarith [hQ x,hQ y]

end WeightedCalderon.HilbertBoundary
