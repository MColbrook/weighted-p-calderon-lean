module
public import FullPaperWeightedBoundaryLiftPrimitives
public import FullPaperWeightedBoundaryFormSourceIdentification
/-! The SAME singular native K and ENTIRE original finite-energy M give a
bounded full rough weighted lift and literal affine minimum. Genuine regular
compact cutoffs and trace equality prove its classical coset. Interior critical
points and the original finite-energy/zero-critical-gradient class are retained.
Codex AI; attributed singular admissibility, trace and projection proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource WeightedCalderon.PhysicalExterior
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem actual_singular_interiorSpace_eq_pure
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    (actualSingularInteriorSpace (toSourceDomain D) hp γ a hγ ha).toSubmodule=
      weightedGradientSpace D.carrier p γ a := by
  let b := actualContinuousSourceBounds (toSourceDomain D) p γ a hγ ha
  have hlo : ∀ᵐ x ∂domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  exact (weightedGradientSpace_eq_singular_source D hp hp2 b.lower b.radius
    b.lower_pos b.radius_pos γ a b.weight_measurable b.field_measurable
    hlo hbound).symm

theorem actual_singular_boundary_lift_is_pure
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : WeakProblem.SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : IsWeightedBoundaryForm D p γ a (fun _ => 1) B) :
    IsWeightedBoundaryLift D p γ a B
      (boundaryLiftOfNative D
        (actualSingularBoundaryLift (toSourceDomain D) hp hp2 γ a hγ ha hne)) := by
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p γ a hγ ha
  let c := actualSingularExteriorCutoff Ds a ha hne
  let M := actualSingularInteriorSpace Ds hp γ a hγ ha
  let K := actualSingularBoundaryLift Ds hp hp2 γ a hγ ha hne
  have hM := actual_singular_interiorSpace_eq_pure D hp hp2 γ a hγ ha
  obtain ⟨A,hBound,hNative⟩ :=
    native_singular_form_of_pure_weighted_boundary_form D hp hp2 γ a hγ ha hne B hB
  apply isWeightedBoundaryLift_of_native D p γ a B M hM K
  · intro f hf
    rw [←actualSingularDataForm_eq_projected,←hNative]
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
    have hReg : ∃ δ : ℝ,0<δ ∧
        ∀ x∈(D.carrier : Set (Space (m+1)))∩tsupport χT.toFun,δ≤‖a x‖ := by
      let C := closure (D.carrier : Set (Space (m+1)))∩tsupport χT.toFun
      have hC : IsCompact C :=
        D.bounded.isCompact_closure.inter_right (isClosed_tsupport χT.toFun)
      by_cases hNe : C.Nonempty
      · obtain ⟨x,hx,hMin⟩ := hC.exists_isMinOn hNe (ha.norm.mono inter_subset_left)
        exact ⟨‖a x‖,norm_pos_iff.mpr (hNon x hx),
          fun y hy => hMin ⟨subset_closure hy.1,hy.2⟩⟩
      · refine ⟨1,by norm_num,?_⟩
        intro x hx
        exact (hNe ⟨x,subset_closure hx.1,hx.2⟩).elim
    obtain ⟨δ,hδ,hReg⟩ := hReg
    refine ⟨χT,hOne,hNon,?_⟩
    intro φ
    let φχ := TestFunction.mul χT φ
    let U := compactBoundaryLift Ds φχ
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
    have hU := compact_regular_collar_lift_singular_admissible
      Ds hp hp2 b.upper b.upper_nonneg γ a b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper (tsupport χT.toFun) δ hδ hReg φχ
      (show tsupport φχ.toFun⊆tsupport χT.toFun from tsupport_mul_subset_left)
    let GU := SingularCompletion.quadraticField hp γ a b.weight_measurable
      b.field_measurable b.weight_nonneg (physicalLpOfL2 Ds hp2 (wkpGradientCLM U))
      (by simpa only [map_zero,add_zero] using hU.2)
    have hG : (GU : Space (m+1)→Space (m+1))=ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x)
          (gradient (fun y => χT y*φ y) x) := by
      filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a
        b.weight_measurable b.field_measurable b.weight_nonneg
        (physicalLpOfL2 Ds hp2 (wkpGradientCLM U)) _,
        coeFn_physicalLpOfL2 Ds hp2 (wkpGradientCLM U),
        compactBoundaryLift_gradient_ae Ds φχ] with x hqx hpx hdx
      simpa only [φχ,TestFunction.mul,tensorSqrt_apply] using!
        hqx.trans (congrArg (fun z => tensorSqrt p (γ x) (a x) z) (hpx.trans hdx))
    let CU := physicalCutoffHilbertLifting Ds c.cutoff.toFun
      c.cutoff.contDiff c.cutoff.hasCompactSupport Φ
    have hCUtrace : physicalTraceTwo Ds CU=physicalBoundaryValueTwo Ds Φ := by
      have h0 := (physicalBoundaryValueTwo_fractionalTraceTwo Ds CU).symm
      change physicalTraceTwo Ds CU=
        physicalBoundaryValueTwo Ds
          (physicalBoundaryCutoff Ds c.cutoff.toFun c.cutoff.contDiff
            c.cutoff.hasCompactSupport Φ) at h0
      rw [physicalBoundaryCutoff_eq_id_of_one_on_frontier Ds c.cutoff.toFun
        c.cutoff.contDiff c.cutoff.hasCompactSupport c.one_frontier,
        ContinuousLinearMap.id_apply] at h0
      exact h0
    have hCU := zero_admissible_physicalCutoffGradient_ae Ds hp hp2 b.upper c.lower
      b.upper_nonneg c.lower_pos γ a b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
      c.cutoff.hasCompactSupport c.window Φ
    have hCanon := quadraticField_physicalCutoffGradient_ae Ds hp hp2 b.upper c.lower
      b.upper_nonneg c.lower_pos γ a b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
      c.cutoff.hasCompactSupport c.window Φ
    have hRes := singular_quadraticField_residual_eq_of_physical_trace Ds hp hp2
      γ a b.weight_measurable b.field_measurable b.weight_nonneg
      CU U (hCUtrace.trans hUtrace.symm) hCU hU
    have hRes' : HilbertAffine.residualProjection M (K Φ)=
        HilbertAffine.residualProjection M GU :=
      (congrArg (HilbertAffine.residualProjection M) hCanon).symm.trans hRes
    unfold boundaryLiftOfNative
    rw [compact_ambient_boundaryH12NativeDatum_eq]
    exact weightedAffineClass_mem_of_residual_eq D.carrier p γ a
      (gradient (fun x => χT x*φ x)) M hM (K Φ) GU hG hRes'

end PalomarPaper
end
