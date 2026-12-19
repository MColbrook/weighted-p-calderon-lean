module
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import FullPaperWeightedBoundaryFormSourceIdentification
public import SourceExtension
/-! The actual variation form itself, not a separately selected quadratic
form, identifies the native preceding form. Whole-frontier singular lifts
are constructed inside the actual O; no caller lift or cost identity is added.
Codex AI; full variation minima, compact trace density and true cutoff reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.PhysicalExterior
open scoped ENNReal Sobolev ContDiff InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem full_weighted_variation_native_form {m : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hg : WeakProblem.SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (f0 : Space (m+1)→ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : HasFullWeightedBoundaryVariation D p gamma f0 a B) :
    nativeBoundaryH12FormPullback D (sourceSmoothBoundaryAtlas D) B
      (hB.1 (sourceSmoothBoundaryAtlas D))=
        actualSuperquadraticDataForm (toSourceDomain D) hp gamma a hg ha := by
  apply nativeBoundaryH12FormPullback_eq_of_compact_diagonal
    D (sourceSmoothBoundaryAtlas D) B (hB.1 (sourceSmoothBoundaryAtlas D))
    (actualSuperquadraticDataForm (toSourceDomain D) hp gamma a hg ha)
  · intro F G
    rw [actualSuperquadraticDataForm_eq_projected]
    exact HilbertBoundary.boundaryForm_symmetric _ _ _
  · intro phi
    obtain ⟨s,_hs,_hss,hPure,_hExt⟩ := (hB.2.2 phi).2
    let Ds := toSourceDomain D
    let b := actualContinuousSourceBounds Ds p gamma a hg ha
    let U := compactBoundaryLift Ds phi
    let F := physicalFractionalTraceTwo Ds U
    have ht : physicalTraceTwo Ds U=physicalBoundaryValueTwo Ds F :=
      (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm
    obtain ⟨r,_hr,_hSelf,hCost,_hInd,_hCross⟩ :=
      actual_superquadratic_physical_minimum_and_conormal
        D hp b.upper b.radius b.upper_nonneg b.radius_pos.le
        gamma a b.weight_measurable b.weight_nonneg b.weight_upper
        b.field_memLp b.field_upper_ae F U ht (gradient phi.toFun)
        (compactBoundaryLift_gradient_ae Ds phi)
    exact hPure.trans hCost.symm

theorem localized_whole_variation_is_weighted_form {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma f0 : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (eta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hEta : tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O)
    (hOne : EqOn eta.toFun (fun _ => 1) (frontier (D.carrier : Set (Space (m+1)))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : HasLocalizedSingularBoundaryVariation D p gamma f0 a O eta.toFun B) :
    IsWeightedBoundaryForm D p gamma a (fun _ => 1) B := by
  have hGammaO : frontier (D.carrier : Set (Space (m+1)))⊆O := by
    intro x hx
    have hEtaX : eta.toFun x≠0 := by rw [hOne hx]; norm_num
    exact hEta ⟨subset_tsupport eta.toFun hEtaX,hx⟩
  have hGammaCompact : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨chi,V,hchi,hchic,hchiO,hV,hGammaV,_hVO,hone,_hRange⟩ :=
    Extension.exists_cutoff_one_near_compact
      (frontier (D.carrier : Set (Space (m+1)))) O hGammaCompact hO hGammaO
  refine ⟨contDiff_const,⟨sourceSmoothBoundaryAtlas D,hB.1 _⟩,hB.2.1,
    chi,V,hchi,hchic,hV,(fun x hx => hGammaV hx.1),hone,?_,?_⟩
  · exact fun x hx => hNon x hx.1
  · intro K
    let phi : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
      ⟨(fun x => chi x*K x),hchi.mul K.contDiff,hchic.mul_right,subset_univ _⟩
    have hPhiSupport : tsupport phi.toFun⊆O :=
      tsupport_mul_subset_left.trans hchiO
    have hPhiBoundary : EqOn phi.toFun (fun x => eta x*K x)
        (frontier (D.carrier : Set (Space (m+1)))) := by
      intro x hx
      change chi x*K x=eta x*K x
      have hEtaOne : eta x=1 := hOne hx
      have hChiOne : chi x=1 := hone (hGammaV hx)
      rw [hChiOne,hEtaOne]
    obtain ⟨r,W,_hm,_hc,_hf,_hSelf,hCost,_hRest⟩ :=
      (hB.2.2 K).2 phi hPhiSupport hPhiBoundary
    change B (fun x => K x.val) (fun x => K x.val)=
      weightedBoundaryCost D.carrier p gamma a (gradient (fun x => chi x*K x)) at hCost
    simpa only [mul_one] using hCost

end PalomarPaper
end
