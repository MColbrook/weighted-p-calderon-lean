module
public import ActualSuperquadraticExteriorSource
public import HilbertZeroWeightedClosure
public import SuperquadraticPhysicalBoundary

/-! Actual H1 test variations in the exact superquadratic DATA completion.
The zero-trace weighted-gradient membership is the existing genuine smooth
density theorem, not a supplied completion certificate. Codex AI
Codex AI; reuses the attributed physical-trace and H1
density proofs in the imports. This proves admissible physical test
variations; physical weak-interface integration remains separate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def actualSuperquadraticGradient
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier) :=
  let b := actualContinuousSourceBounds D p γ a hγ ha
  (superquadraticTensorSqrtLpTwo p b.upper b.radius hp.le
    b.upper_nonneg b.radius_pos.le γ a b.weight_measurable
    b.field_memLp.aestronglyMeasurable b.weight_nonneg b.weight_upper
    b.field_upper_ae).comp wkpGradientCLM

theorem actualSuperquadraticGradient_apply_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (U : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) :
    (actualSuperquadraticGradient D hp γ a hγ ha U :
      Space (m+1) → Space (m+1)) =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM U x)) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  exact coeFn_superquadraticTensorSqrtLpTwo D hp.le b.upper b.radius
    b.upper_nonneg b.radius_pos.le γ a b.weight_measurable
    b.field_memLp.aestronglyMeasurable b.weight_nonneg b.weight_upper
    b.field_upper_ae (wkpGradientCLM U)

theorem actualSuperquadraticBoundaryLift_eq_gradient_lifting
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D 2) :
    actualSuperquadraticBoundaryLift D hp γ a hγ ha F =
      actualSuperquadraticGradient D hp γ a hγ ha (physicalHilbertLifting D F) := rfl

theorem actualSuperquadraticGradient_mem_of_H10
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (U : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
      (D.carrier : Set (Space (m+1)))) :
    actualSuperquadraticGradient D hp γ a hγ ha U.val ∈
      actualSuperquadraticInteriorSpace D hp γ a hγ ha := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  exact superquadratic_H10_weightedGradient_mem_closure D hp
    b.upper b.radius b.upper_nonneg b.radius_pos.le γ a
    b.weight_measurable b.weight_nonneg b.weight_upper
    b.field_memLp b.field_upper_ae U

theorem exists_actual_superquadratic_H1_variation_of_trace
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D 2)
    (U : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F) :
    ∃ z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule,
      actualSuperquadraticBoundaryLift D hp γ a hγ ha F + z.val =
        actualSuperquadraticGradient D hp γ a hγ ha U := by
  have hz := (physicalTraceTwo_eq_iff_sub_mem_H10 D U
    (physicalHilbertLifting D F)).mp
      (hU.trans (physicalTraceTwo_lifting D F).symm)
  let W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
      (D.carrier : Set (Space (m+1))) := ⟨U - physicalHilbertLifting D F,hz⟩
  have hmem := actualSuperquadraticGradient_mem_of_H10 D hp γ a hγ ha W
  refine ⟨⟨actualSuperquadraticGradient D hp γ a hγ ha W.val,hmem⟩,?_⟩
  rw [actualSuperquadraticBoundaryLift_eq_gradient_lifting]
  change actualSuperquadraticGradient D hp γ a hγ ha (physicalHilbertLifting D F) +
    actualSuperquadraticGradient D hp γ a hγ ha (U - physicalHilbertLifting D F) = _
  rw [map_sub]
  abel

end WeightedCalderon.PhysicalExterior
