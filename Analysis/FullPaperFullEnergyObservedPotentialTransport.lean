module
public import FullPaperCoupledCompactPointPotentials
/-! Full-energy specializations while the native Hilbert pair is abstract.
Only the transported pure space receives functional/test point applications. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.ExteriorHilbert WeightedCalderon.PhysicalExterior
open WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {X Y Ftype : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup Ftype] [NormedSpace ℝ Ftype]

theorem transported_fullEnergyPairSource_observed_reading
    (B : X→L[ℝ]StrongDual ℝ X) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ]Y) (hB : IsCoercive B) (e : (X×M)≃ₗᵢ[ℝ]Ftype)
    (G : (X×M)→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W : Opens (Space (m+1))) (f : Lp ℝ 2 (domainMeasure W)) :
    let ell := (innerSL ℝ f).comp (coupledWindowBaseReadout W G);
    let state := e (fullEnergyPairSource B M L hB ell);
    ∀ test : Ftype,
      Integrable (fun x => f x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
        (domainMeasure W) ∧
      transportedPairForm e (coerciveExtendedForm B M L) state test=
        ∫ x,f x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
            ∂domainMeasure W :=
  transported_observed_source_weak_reading e (coerciveExtendedForm B M L)
    (fullEnergyPairSource B M L hB) (fullEnergyPairSource_equation B M L hB) G W f

theorem transported_fullEnergyPairSource_compact_potentials
    (B : X→L[ℝ]StrongDual ℝ X) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ]Y) (hB : IsCoercive B) (e : (X×M)≃ₗᵢ[ℝ]Ftype)
    (G : (X×M)→L[ℝ]HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (W V : Opens (Space (m+1))) (hVW : (V : Set (Space (m+1)))⊆W)
    (H : Space (m+1)×Space (m+1)→ℝ)
    (hPot : ∀ f : SmoothTest W,tsupport f.toFun⊆V →
      let F := nativeCompactTestSource (W : Set (Space (m+1))) (globalizeNativeTest f);
      let ell := (innerSL ℝ F).comp (coupledWindowBaseReadout W G);
      ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
        v=ᵐ[domainMeasure V]
          (coupledWindowBaseReadout W G (fullEnergyPairSource B M L hB ell) : Space (m+1)→ℝ) ∧
        ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
          (∫ y,H (x,y)*f y ∂domainMeasure W)=v x) :
    ∀ f : SmoothTest W,tsupport f.toFun⊆V →
      ∃ (ell : StrongDual ℝ Ftype) (v : Space (m+1)→ℝ),
        (∀ test,Integrable (fun x => f x*hkBase
          ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x)
          (domainMeasure W) ∧
          ell test=∫ x,f x*hkBase
            ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
              ∂domainMeasure W) ∧
        ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
        v=ᵐ[domainMeasure V] hkBase
          ⟨coupledGlobalJetReadout e G
              (transportedPairSource e (fullEnergyPairSource B M L hB) ell),
            coupledGlobalJetReadout_isHkJet e G
              (transportedPairSource e (fullEnergyPairSource B M L hB) ell)⟩ ∧
        ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
          (∫ y,H (x,y)*f y ∂domainMeasure W)=v x :=
  transported_compact_potentials_of_same_full_source e (coerciveExtendedForm B M L)
    (fullEnergyPairSource B M L hB) (fullEnergyPairSource_equation B M L hB)
    G W V hVW H hPot
end PalomarPaper
