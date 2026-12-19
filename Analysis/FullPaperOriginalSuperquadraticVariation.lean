module
public import production_contract_full.SecondVariationStatements
public import FullPaperSuperquadraticPhysicalMinimum
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperForwardEnergySourceBridge
public import FullPaperH01SourceBridge
public import FullPaperH1CompactTraceBridge
public import OriginalSuperquadraticSecondVariation
/-! The complete original superquadratic second-variation theorem on the
Mathlib-only statement surface. The original weak state supplies the
background before all directions. Full H1/2 boundedness, every Sobolev
energy extension, the same unique weighted minimum, every H1 lift and
the literal variational conormal integral are preserved. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal NNReal Topology InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem superquadratic_second_variation : SuperquadraticSecondVariation := by
  intro m D hn p hp γ hγ f0 hf0 u a0 hu ht
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let Ds := toSourceDomain D
  have hp1 : 1 < p := by linarith
  have hgammaS : WeakProblem.SmoothPositiveWeight Ds.carrier γ := hγ
  have huS := (weakSolution_iff_source D.carrier p γ u a0).mp hu
  let F := originalSmoothBoundaryDatum Ds hp1 f0 hf0
  have hF := original_sameTrace_geometricTrace_smoothDatum Ds hp1 f0 hf0 u a0 huS.2.1 ht
  obtain ⟨w,hw,ha,hwC1,hwc,hEq,hAE,hGAE,hReg,hAll⟩ :=
    exists_original_superquadratic_second_reduced_energy_variation Ds hn hp γ hγ
      f0 hf0 u a0 huS ht F hF
  let a := gradient w
  let b := actualContinuousSourceBounds Ds p γ a hγ ha
  let C := coefficientBound Ds hγ
  let hC := coefficientBound_nonneg Ds hγ
  let hLo := smoothWeight_nonneg_ae Ds hγ
  let hHi := coefficientBound_upper Ds hγ
  let hBound := actualContinuousSourceBounds_radius_ae (p := p) Ds γ a hγ ha
  let Q := superquadraticPhysicalBoundaryForm Ds hp C b.radius hC b.radius_pos.le γ a
    hgammaS.aestronglyMeasurable hLo hHi hw.2.1.gradient_memLp hBound
  let B := boundaryH12FormOfNative D Q
  have hSym : ∀ Φ Ψ : BoundaryData Ds 2,Q Φ Ψ=Q Ψ Φ := hAll.1.1
  have hPos : ∀ Φ : BoundaryData Ds 2,0 ≤ Q Φ Φ := hAll.1.2.1
  obtain ⟨CQ,hCQ⟩ := hAll.1.2.2.2.1
  refine ⟨w,hwC1,hwc,(weakSolution_iff_source D.carrier p γ w (gradient w)).mpr hw,
    hEq,hAE,hGAE,hReg,B,?_,?_,?_⟩
  · intro A
    exact boundaryH12FormOfNative_bounded_symmetric D A Q hSym
      ⟨(CQ : ℝ),CQ.coe_nonneg,hCQ⟩
  · intro f _hf
    exact hPos _
  · intro K
    let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds K)
    have hΦ : physicalTraceTwo Ds (compactBoundaryLift Ds K)=physicalBoundaryValueTwo Ds Φ :=
      (physicalBoundaryValueTwo_fractionalTraceTwo Ds (compactBoundaryLift Ds K)).symm
    have hBK : B (fun x => K x.val) (fun x => K x.val)=Q Φ Φ := by
      simp only [B,boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq,Φ,Ds]
    constructor
    · intro H hH hMemH hSame
      let HK := originalSmoothBoundaryDatum Ds hp1 K.toFun K.contDiff
      have hHK := original_sameTrace_geometricTrace_smoothDatum Ds hp1 K.toFun K.contDiff
        H hH ((memW1p_iff_source D.carrier p H hH).mp hMemH) hSame
      have hM0 := (memW1p_iff_source D.carrier p f0 (gradient f0)).mpr
        (originalSmoothDatumMemW1p (p := p) Ds f0 hf0)
      have hG0 := geometricTrace_originalSmoothBoundaryDatum Ds hp1 f0 hf0
      have hFun : reducedEnergyQuotient D.carrier p γ f0 (gradient f0) H hH=
          fun t : ℝ => (2/t^2)*
            (nonlinearBoundaryEnergy Ds hn hp1 γ hγ (F+t • HK)-
              nonlinearBoundaryEnergy Ds hn hp1 γ hγ F-
              t*nonlinearDN Ds hn hp1 γ hγ F HK) := by
        funext t
        exact reducedEnergyQuotient_eq_native D hn hp1 γ hγ f0 (gradient f0) hM0 F hG0
          H hH hMemH HK hHK t
      rw [hFun]
      have hLim := (hAll.1.2.2.2.2.2 HK).1
      simpa only [B,boundaryH12FormOfNative,
        compact_ambient_boundaryH12NativeDatum_eq_higher D hp K,HK] using! hLim
    · obtain ⟨r,hr,hNorm,hCost,hInd,hCon⟩ :=
        actual_superquadratic_physical_minimum_and_conormal D hp C b.radius hC b.radius_pos.le
          γ a hgammaS.aestronglyMeasurable hLo hHi hw.2.1.gradient_memLp hBound Φ
          (compactBoundaryLift Ds K) hΦ (gradient K.toFun) (compactBoundaryLift_gradient_ae Ds K)
      refine ⟨r,hr,hBK.trans hNorm,hBK.trans hCost,?_⟩
      intro U hU
      have hTraceU := physicalTraceTwo_eq_compact_of_sameTrace D U K hU
      refine ⟨hInd (toNativeHk U) (h1Gradient U) hTraceU
        (h1Gradient_eq_native_ae U).symm,?_⟩
      intro L V hV
      have hTraceV := physicalTraceTwo_eq_compact_of_sameTrace D V L hV
      obtain ⟨hInt,hVal⟩ := hCon
        (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds L))
        (toNativeHk V) (h1Gradient V) hTraceV (h1Gradient_eq_native_ae V).symm
      refine ⟨hInt,?_⟩
      exact (show B (fun x => K x.val) (fun x => L x.val)=
        Q Φ (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds L)) by
          simp only [B,boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq,Φ,Ds]).trans hVal

end PalomarPaper
end
