module
public import SmoothClosureW1p
public import PDE.FDeriv.Calculus
/-! Exact finite Euclidean coordinate readings of a genuine Frechet
derivative, proved before choosing any ambient representatives.
This avoids normalizing the implementation of a chosen scalar while
retaining its actual derivative. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open WeightedCalderon.WeakProblem
open scoped Gradient
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_gradient_coordinate_of_fderiv_eq_sum {n : ℕ}
    (F : Space n → ℝ) (x : Space n) (g : Fin n → ℝ)
    (hD : fderiv ℝ F x=∑ i : Fin n,g i • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ))
    (i : Fin n) :
    gradient F x i=g i := by
  rw [PDE.gradient_apply_eq_partialDeriv]
  change fderiv ℝ F x (EuclideanSpace.single i 1)=_
  rw [hD]
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    EuclideanSpace.coe_proj,Pi.single_apply]

end WeightedCalderon.Nonlinear
end
