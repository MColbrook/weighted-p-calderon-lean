module
public import FullPaperSuperquadraticPhysicalMinimum
public import ActualSuperquadraticDataForm
public import BoundaryLiftCutoffProduct
public import BoundaryCollarCutoff
/-! The source-selected superquadratic form equals the literal pure weighted
cost of EVERY compact smooth cutoff lift fixing the frontier. Genuine
same-trace extension independence supplies the exact SAME form, not a
reselected quadratic cost. Codex AI; attributed all-H1 minimum/cost and
actual compact trace product proofs are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal Sobolev ContDiff InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actual_superquadratic_data_compact_cost_of_frontier_cutoff
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ))
    (hone : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    actualSuperquadraticDataForm (toSourceDomain D) hp γ a hγ ha
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))=
      weightedBoundaryCost D.carrier p γ a
        (gradient (fun x => χ.toFun x*φ.toFun x)) := by
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p γ a hγ ha
  let U := compactBoundaryLift Ds (TestFunction.mul χ φ)
  let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds φ)
  have hT : physicalFractionalTraceTwo Ds U=Φ := by
    rw [show physicalFractionalTraceTwo Ds U=
        physicalBoundaryCutoff Ds χ.toFun χ.contDiff χ.hasCompactSupport Φ from
      (physicalBoundaryCutoff_fractional_lift_product Ds χ φ).symm,
      physicalBoundaryCutoff_eq_id_of_one_on_frontier Ds χ.toFun χ.contDiff
        χ.hasCompactSupport hone,ContinuousLinearMap.id_apply]
  have hUtrace : physicalTraceTwo Ds U=physicalBoundaryValueTwo Ds Φ :=
    (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm.trans
      (congrArg (physicalBoundaryValueTwo Ds) hT)
  have hRead : (wkpGradientCLM U : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]gradient (fun x => χ.toFun x*φ.toFun x) := by
    simpa only [U,TestFunction.mul] using!
      (compactBoundaryLift_gradient_ae Ds (TestFunction.mul χ φ))
  obtain ⟨r,_hr,_hSelf,hCost,_hInd,_hCross⟩ :=
    actual_superquadratic_physical_minimum_and_conormal
      D hp b.upper b.radius b.upper_nonneg b.radius_pos.le
      γ a b.weight_measurable b.weight_nonneg b.weight_upper
      b.field_memLp b.field_upper_ae Φ U hUtrace _ hRead
  exact hCost

end PalomarPaper
end
