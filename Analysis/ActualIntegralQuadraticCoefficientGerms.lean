module
public import ActualIntegralQuadraticCoordinateCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
/-! Literal integral coefficients respect actual derivative germs and
translation of the reference point. These are equalities of the true
Frechet derivatives and Bochner integrals, with no smoothness or
coefficient certificate supplied. Codex AI; Mathlib germ and
translation invariance of actual Frechet derivatives are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_fderiv_fderiv_const_add
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X→Y) (x z : X) :
    fderiv ℝ (fderiv ℝ (fun v => f (x+v))) z=
      fderiv ℝ (fderiv ℝ f) (x+z) := by
  have hFirst : fderiv ℝ (fun v => f (x+v))=(fun v => fderiv ℝ f (x+v)) := by
    funext v
    exact fderiv_comp_add_left x
  rw [hFirst,fderiv_comp_add_left]

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_integral_quadratic_coordinate_coefficient_translation
    (f : E→F) (x z : E) (i j : Fin n) :
    actualIntegralQuadraticCoordinateCoefficient (fun v => f (x+v)) 0 z i j=
      actualIntegralQuadraticCoordinateCoefficient f x z i j := by
  unfold actualIntegralQuadraticCoordinateCoefficient
  simp only [zero_add,actual_fderiv_fderiv_const_add]

theorem actual_integral_quadratic_coordinate_coefficient_eq_of_segment_germs
    (f g : E→F) (x z : E) (i j : Fin n)
    (hGerm : ∀ t∈Icc (0:ℝ) 1,f=ᶠ[𝓝 (x+t • z)] g) :
    actualIntegralQuadraticCoordinateCoefficient f x z i j=
      actualIntegralQuadraticCoordinateCoefficient g x z i j := by
  unfold actualIntegralQuadraticCoordinateCoefficient
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  exact congrArg (fun B : E→L[ℝ]E→L[ℝ]F => (1-t) •
      B (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
    (((hGerm t ht').fderiv (𝕜 := ℝ)).fderiv_eq)

end WeightedCalderon
end
