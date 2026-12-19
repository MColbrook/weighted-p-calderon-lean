module
public import ActualCenteredChartStatePositivity
/-! The actual positive state matrix gives a NONZERO derivative of the literal
scalar normal flux in the normal gradient variable. The scalar derivative is
computed by the real coordinate CLM chain rule; no invertibility hypothesis or
desired implicit solution is inserted. Mathlib coordinate/PosDef proofs reused
with attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem actual_normal_scalar_flux_derivative_nonzero_of_posDef
    (normal : Fin n) (B : X × X → X) (y z : X)
    (hB : DifferentiableAt ℝ B (y,z))
    (hA : Matrix.PosDef (fun i j => fderiv ℝ B (y,z) (0,EuclideanSpace.single j 1) i)) :
    fderiv ℝ (fun q => B q normal) (y,z) (0,EuclideanSpace.single normal 1) ≠ 0 := by
  have hScalar : HasFDerivAt (fun q => B q normal)
      ((EuclideanSpace.proj normal).comp (fderiv ℝ B (y,z))) (y,z) :=
    by simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj normal : X →L[ℝ] ℝ).hasFDerivAt.comp (y,z) hB.hasFDerivAt)
  rw [hScalar.fderiv]
  exact ne_of_gt hA.diag_pos

end WeightedCalderon.CriticalRegularity
