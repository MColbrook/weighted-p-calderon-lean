module
public import FullPaperCoupledGlobalJetReadout
public import ActualCompactMatchedKernelPotential
/-! The SAME full-pair inverse and SAME native compact-source potential are
identified on the actual pure H1 jet reading, including source support/poles. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P Q : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem transported_compact_potentials_of_same_full_source
    (e : P ≃ₗᵢ[ℝ] Q) (b : P→L[ℝ]StrongDual ℝ P)
    (S : StrongDual ℝ P→L[ℝ]P)
    (hS : ∀ ell : StrongDual ℝ P,∀ v,b (S ell) v=ell v)
    (G : P→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W V : Opens (Space (m+1))) (hVW : (V : Set (Space (m+1)))⊆W)
    (H : Space (m+1)×Space (m+1)→ℝ)
    (hPot : ∀ f : SmoothTest W,tsupport f.toFun⊆V →
      let F := nativeCompactTestSource (W : Set (Space (m+1))) (globalizeNativeTest f);
      let ell := (innerSL ℝ F).comp (coupledWindowBaseReadout W G);
      ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
        v=ᵐ[domainMeasure V] (coupledWindowBaseReadout W G (S ell) : Space (m+1)→ℝ) ∧
        ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
          (∫ y,H (x,y)*f y ∂domainMeasure W)=v x) :
    ∀ f : SmoothTest W,tsupport f.toFun⊆V →
      ∃ (ell : StrongDual ℝ Q) (v : Space (m+1)→ℝ),
        (∀ test,Integrable (fun x => f x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
          (domainMeasure W) ∧
          ell test=∫ x,f x*hkBase
            ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
              ∂domainMeasure W) ∧
        ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
        v=ᵐ[domainMeasure V] hkBase
          ⟨coupledGlobalJetReadout e G (transportedPairSource e S ell),
            coupledGlobalJetReadout_isHkJet e G (transportedPairSource e S ell)⟩ ∧
        ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
          (∫ y,H (x,y)*f y ∂domainMeasure W)=v x := by
  intro f hf
  let F := nativeCompactTestSource (W : Set (Space (m+1))) (globalizeNativeTest f)
  let ellN := (innerSL ℝ F).comp (coupledWindowBaseReadout W G)
  let ell := ellN.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let state := e (S ellN)
  have hF : (F : Space (m+1)→ℝ)=ᵐ[domainMeasure W] f.toFun :=
    nativeCompactTestSource_ae _ _
  have hEll : ell.comp e.toContinuousLinearEquiv.toContinuousLinearMap=ellN := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ell,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.symm_apply_apply]
  have hState : transportedPairSource e S ell=state := by
    change e (S (ell.comp e.toContinuousLinearEquiv.toContinuousLinearMap))=_
    rw [hEll]
  obtain ⟨v,hv,hvAE,hIntegral⟩ := hPot f hf
  refine ⟨ell,v,?_,hv,?_,hIntegral⟩
  · intro test
    have hWeak := transported_observed_source_weak_reading e b S hS G W F test
    have hAE :
        (fun x => F x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
        =ᵐ[domainMeasure W]
        fun x => f x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x := by
      filter_upwards [hF] with x hx
      rw [hx]
      rfl
    have hEq := transportedPairSource_equation e b S hS ell test
    rw [hState] at hEq
    exact ⟨hWeak.1.congr hAE,hEq.symm.trans (hWeak.2.trans (integral_congr_ae hAE))⟩
  · have hRow := coupledGlobalJetReadout_base_restrict_ae e G W
      (transportedPairSource e S ell)
    rw [hState] at hRow
    have hRow' :
        (coupledWindowBaseReadout W G (S ellN) : Space (m+1)→ℝ)
          =ᵐ[domainMeasure W] hkBase
            ⟨coupledGlobalJetReadout e G state,coupledGlobalJetReadout_isHkJet e G state⟩ := by
      simpa only [state,LinearIsometryEquiv.symm_apply_apply] using hRow
    rw [hState]
    exact hvAE.trans (ae_restrict_of_ae_restrict_of_subset hVW hRow')
end PalomarPaper
