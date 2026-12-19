module
public import FullPaperSingularPhysicalMinimum
public import ActualSingularDataForm
public import SingularSmoothCollarLiftIndependence
public import BoundaryLiftCutoffProduct
/-! The source-selected singular whole-boundary form has the literal pure
weighted cost of EVERY genuine regular compact cutoff lift of each compact
smooth trace. The cutoff/window independence and lift admissibility are
proved native facts, and the same actual residual supplies the pure minimum.
No nonlinear weak state or supplied energy/trace identity is used. Codex AI;
attributed singular regular-lift, full cutoff DATA and pure closed-space bridges. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open scoped ENNReal Sobolev ContDiff InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actual_singular_data_compact_cost_of_regular_cutoff
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ))
    (hone : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1)
    (δ : ℝ) (hδ : 0<δ)
    (hReg : ∀ x∈(D.carrier : Set (Space (m+1)))∩tsupport χ.toFun,δ≤‖a x‖)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ)) :
    actualSingularDataForm (toSourceDomain D) hp hp2 γ a hγ ha hne
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ))=
      weightedBoundaryCost D.carrier p γ a
        (gradient (fun x => χ.toFun x*φ.toFun x)) := by
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p γ a hγ ha
  have hlo : ∀ᵐ x∂domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x∂domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  have hWindow : ∀ᵐ x∂domainMeasure D.carrier,
      x∈tsupport χ.toFun → δ≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hs
    exact hReg x ⟨hx,hs⟩
  let φχ := TestFunction.mul χ φ
  have hSupport : tsupport φχ.toFun⊆tsupport χ.toFun := by
    exact tsupport_mul_subset_left
  let U := compactBoundaryLift Ds φχ
  let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds φ)
  have hUtrace : physicalTraceTwo Ds U=
      physicalBoundaryValueTwo Ds
        (physicalBoundaryCutoff Ds χ.toFun χ.contDiff χ.hasCompactSupport Φ) := by
    rw [physicalBoundaryCutoff_fractional_lift_product]
    exact (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm
  have hU := compact_regular_collar_lift_singular_admissible
    Ds hp hp2 b.upper b.upper_nonneg γ a b.weight_measurable b.field_measurable
    b.weight_nonneg b.weight_upper (tsupport χ.toFun) δ hδ hReg φχ hSupport
  have hRead : (wkpGradientCLM U : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]gradient (fun x => χ.toFun x*φ.toFun x) := by
    simpa only [U,φχ,TestFunction.mul] using!
      (compactBoundaryLift_gradient_ae Ds φχ)
  obtain ⟨r,_hr,_hSelf,hCost,_hCross⟩ :=
    actual_singular_physical_minimum_and_conormal
      D hp hp2 b.lower b.radius b.upper δ b.lower_pos b.radius_pos
      b.upper_nonneg hδ γ a b.weight_measurable b.field_measurable
      hlo b.weight_upper hbound χ.toFun χ.contDiff χ.hasCompactSupport
      hWindow Φ U hUtrace hU _ hRead
  have hData := actualSingularDataForm_eq_regular
    Ds hp hp2 γ a hγ ha hne δ hδ χ hWindow hone
  rw [hData]
  exact hCost

end PalomarPaper
end
