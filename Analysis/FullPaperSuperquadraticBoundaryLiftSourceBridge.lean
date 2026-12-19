module
public import FullPaperWeightedBoundaryLiftPrimitives
public import FullPaperWeightedBoundaryFormSourceIdentification
/-! The full rough superquadratic weighted boundary lift is the SAME actual
native K on the SAME entire M. A genuine regular compact cutoff gives its
classical affine coset; no equality of unrelated unprojected lifts is assumed.
Codex AI, using attributed physical trace, extension and minimum proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.PhysicalExterior
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem actual_superquadratic_interiorSpace_eq_pure
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    (actualSuperquadraticInteriorSpace (toSourceDomain D) hp γ a hγ ha).toSubmodule=
      weightedGradientSpace D.carrier p γ a := by
  let b := actualContinuousSourceBounds (toSourceDomain D) p γ a hγ ha
  exact (weightedGradientSpace_eq_superquadratic_source D.carrier b.upper hp
    b.upper_nonneg γ a b.weight_measurable b.weight_nonneg b.weight_upper
    b.field_memLp).symm

theorem actual_superquadratic_boundary_lift_is_pure
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsWeightedBoundaryForm D p γ a (fun _ => 1) B) :
    IsWeightedBoundaryLift D p γ a B
      (boundaryLiftOfNative D
        (actualSuperquadraticBoundaryLift (toSourceDomain D) hp γ a hγ ha)) := by
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p γ a hγ ha
  let M := actualSuperquadraticInteriorSpace Ds hp γ a hγ ha
  let K := actualSuperquadraticBoundaryLift Ds hp γ a hγ ha
  have hM := actual_superquadratic_interiorSpace_eq_pure D hp γ a hγ ha
  obtain ⟨A,hBound,hNative⟩ :=
    native_superquadratic_form_of_pure_weighted_boundary_form D hp γ a hγ ha B hB
  apply isWeightedBoundaryLift_of_native D p γ a B M hM K
  · intro f hf
    rw [←actualSuperquadraticDataForm_eq_projected,←hNative]
    exact boundaryH12FormOfNative_pullback D A B hBound f f hf hf
  · rcases hB with ⟨_hEta,_hBB,_hPos,χ,V,hχ,hχc,_hV,hΓV,hone,hNon,_hCost⟩
    let χT : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
      ⟨χ,hχ,hχc,subset_univ _⟩
    have hOne : EqOn χT.toFun (fun _ => 1)
        (frontier (D.carrier : Set (Space (m+1)))) := by
      intro x hx
      apply hone x
      apply hΓV
      exact ⟨hx,subset_closure (by simp)⟩
    refine ⟨χT,hOne,hNon,?_⟩
    intro φ
    let U := compactBoundaryLift Ds (TestFunction.mul χT φ)
    let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds φ)
    have hT : physicalFractionalTraceTwo Ds U=Φ := by
      rw [show physicalFractionalTraceTwo Ds U=
          physicalBoundaryCutoff Ds χT.toFun χT.contDiff χT.hasCompactSupport Φ from
        (physicalBoundaryCutoff_fractional_lift_product Ds χT φ).symm,
        physicalBoundaryCutoff_eq_id_of_one_on_frontier Ds χT.toFun χT.contDiff
          χT.hasCompactSupport hOne,ContinuousLinearMap.id_apply]
    have hUtrace : physicalTraceTwo Ds U=physicalBoundaryValueTwo Ds Φ :=
      (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm.trans
        (congrArg (physicalBoundaryValueTwo Ds) hT)
    let T := boundedH1WeightedGradient Ds b.upper b.radius hp b.upper_nonneg
      b.radius_pos.le γ a b.weight_measurable b.weight_nonneg b.weight_upper
      b.field_memLp b.field_upper_ae
    have hG : (T U : Space (m+1)→Space (m+1))=ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x)
          (gradient (fun y => χT y*φ y) x) := by
      have hRead := compactBoundaryLift_gradient_ae Ds (TestFunction.mul χT φ)
      filter_upwards [boundedH1WeightedGradient_ae Ds b.upper b.radius hp
        b.upper_nonneg b.radius_pos.le γ a b.weight_measurable b.weight_nonneg
        b.weight_upper b.field_memLp b.field_upper_ae U,hRead] with x hx hdx
      simpa only [TestFunction.mul,tensorSqrt_apply] using!
        hx.trans (congrArg (fun z => tensorSqrt p (γ x) (a x) z) hdx)
    have hRes : HilbertAffine.residualProjection M (K Φ)=
        HilbertAffine.residualProjection M (T U) :=
      superquadratic_residualGradient_eq_of_trace_eq Ds hp b.upper b.radius
        b.upper_nonneg b.radius_pos.le γ a b.weight_measurable b.weight_nonneg
        b.weight_upper b.field_memLp b.field_upper_ae
        (physicalHilbertLifting Ds Φ) U
        ((physicalTraceTwo_lifting Ds Φ).trans hUtrace.symm)
    unfold boundaryLiftOfNative
    rw [compact_ambient_boundaryH12NativeDatum_eq]
    exact weightedAffineClass_mem_of_residual_eq D.carrier p γ a
      (gradient (fun x => χT x*φ x)) M hM (K Φ) (T U) hG hRes

end PalomarPaper
end
