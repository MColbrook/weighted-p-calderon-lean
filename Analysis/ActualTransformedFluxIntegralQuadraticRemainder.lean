module
public import ActualIntegralQuadraticCoordinateCoefficients
public import TransformedFlux
/-! Literal D136 for the SAME real transformed flux in source (6.2).
The Jacobian pushforward and quadratic-power formulas are already proved
in TransformedFlux. Here the actual Frechet-subtracted remainder has the
literal integral coefficients, with exact zero value and state derivative.
All real exponents are retained off the true singular set. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def actualTransformedFluxQuadraticRemainder (p γ j : ℝ)
    (J : E→L[ℝ]E) (Z z : E) : E :=
  transformedFlux p γ j J (Z+z)-transformedFlux p γ j J Z-
    fderiv ℝ (transformedFlux p γ j J) Z z

theorem actual_transformedFlux_literal_integral_quadratic_remainder
    (p γ j : ℝ) (J : E→L[ℝ]E) (Z z : E)
    (hSegment : ∀ t∈Icc (0:ℝ) 1,J.adjoint (Z+t • z)≠0) :
    actualTransformedFluxQuadraticRemainder p γ j J Z z=
      ∑ i : Fin n,∑ k : Fin n,(z i*z k) •
        WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
          (transformedFlux p γ j J) Z z i k := by
  exact WeightedCalderon.actual_integral_quadratic_coordinate_factorization
    (transformedFlux p γ j J) Z z
    (fun t ht => (transformedFlux_contDiffAt p γ j J (Z+t • z)
      (hSegment t ht)).of_le (by simp))

theorem actual_transformedFlux_quadratic_remainder_zero
    (p γ j : ℝ) (J : E→L[ℝ]E) (Z : E) :
    actualTransformedFluxQuadraticRemainder p γ j J Z 0=0 := by
  simp only [actualTransformedFluxQuadraticRemainder,add_zero,map_zero,sub_self,sub_zero]

theorem actual_transformedFlux_quadratic_remainder_fderiv_zero
    (p γ j : ℝ) (J : E→L[ℝ]E) (Z : E) (hZ : J.adjoint Z≠0) :
    fderiv ℝ (actualTransformedFluxQuadraticRemainder p γ j J Z) 0=0 := by
  let F := transformedFlux p γ j J
  let L := fderiv ℝ F Z
  have hF : HasFDerivAt F L Z :=
    ((transformedFlux_contDiffAt p γ j J Z hZ).differentiableAt (by simp)).hasFDerivAt
  have hIn : HasFDerivAt (fun z : E => Z+z) (ContinuousLinearMap.id ℝ E) (0:E) := by
    simpa only [zero_add] using!
      (hasFDerivAt_const Z (0:E)).add (hasFDerivAt_id (0:E))
  have hF' : HasFDerivAt F L (Z+(0:E)) := by
    simpa only [add_zero] using! hF
  have hShift : HasFDerivAt (fun z : E => F (Z+z)) L 0 := by
    simpa only [ContinuousLinearMap.comp_id] using! hF'.comp (0:E) hIn
  have h := (hShift.sub (hasFDerivAt_const (F Z) (0:E))).sub L.hasFDerivAt
  have hZero : HasFDerivAt (actualTransformedFluxQuadraticRemainder p γ j J Z)
      (0 : E→L[ℝ]E) 0 := by
    simpa only [actualTransformedFluxQuadraticRemainder,F,L,sub_zero,sub_self] using! h
  exact hZero.fderiv

end WeightedCalderon.Profile
end
