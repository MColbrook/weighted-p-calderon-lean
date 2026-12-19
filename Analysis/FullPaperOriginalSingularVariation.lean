module
public import production_contract_full.SingularVariationStatements
public import FullPaperSingularPhysicalMinimum
public import FullPaperSingularMinimumTraceIndependence
public import FullPaperSingularAffineCorrectorBridge
public import FullPaperSingularFiniteH1LiftBridge
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperForwardEnergySourceBridge
public import FullPaperH1CompactTraceBridge
public import FullPaperSingularCompactBoundaryDirection
public import OriginalSingularSecondVariation
public import PhysicalSchwartzTraceIdentification
/-! Original singular second variation with the actual full constrained H01
minimum and SAME weighted conormal field. Every smooth regular-collar lift
and every genuine admissible H1 extension is retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal NNReal Topology InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem singular_second_variation : SingularSecondVariation := by
  intro m D hn p hp hp2 γ hγ f0 hf0 u a0 hu ht
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  let Ds := toSourceDomain D
  have hgammaS : WeakProblem.SmoothPositiveWeight Ds.carrier γ := hγ
  have huS := (weakSolution_iff_source D.carrier p γ u a0).mp hu
  let F := originalSmoothBoundaryDatum Ds hp f0 hf0
  have hF := original_sameTrace_geometricTrace_smoothDatum Ds hp f0 hf0 u a0 huS.2.1 ht
  obtain ⟨w,hw,ha,hwC1,hwc,hEq,hAE,hGAE,hReg,hAll⟩ :=
    exists_original_singular_second_reduced_energy_variation Ds hn hp hp2 γ hgammaS
      f0 hf0 u a0 huS ht F hF
  let a := gradient w
  let b := actualContinuousSourceBounds Ds p γ a hgammaS ha
  let C := coefficientBound Ds hgammaS
  let hC := coefficientBound_nonneg Ds hgammaS
  let hLo := smoothWeight_nonneg_ae Ds hgammaS
  let hHi := coefficientBound_upper Ds hgammaS
  have hLower : ∀ᵐ x ∂domainMeasure D.carrier,b.lower ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ b.radius := b.field_upper_ae
  refine ⟨w,hwC1,hwc,(weakSolution_iff_source D.carrier p γ w (gradient w)).mpr hw,
    hEq,hAE,hGAE,hReg,?_⟩
  intro O hO δ hδ hBand η hηO
  have hPacket := hAll O hO δ hδ hBand η.toFun η.contDiff η.hasCompactSupport hηO
  obtain ⟨χ,hχ,hχc,hχO,hχη,hCut,hCore⟩ := hPacket.1
  let Q := singularPhysicalDNForm Ds hp hp2 hgammaS hw δ hδ χ hχ hχc
  let B := boundaryH12FormOfNative D Q
  have hSym : ∀ Φ Ψ : BoundaryData Ds 2,Q Φ Ψ=Q Ψ Φ := hCore.1
  have hPos : ∀ Φ : BoundaryData Ds 2,0 ≤ Q Φ Φ := hCore.2.1
  obtain ⟨CQ,hCQ⟩ := hCore.2.2.2.1
  have hWindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ → δ≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hs
    exact hBand x ⟨hx,hχO hs⟩
  let χT : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  have hTrace (K φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
      (he : EqOn φ.toFun (fun x => η x*K x) (frontier (D.carrier : Set (Space (m+1))))) :
      physicalTraceTwo Ds (compactBoundaryLift Ds φ)=
        physicalBoundaryValueTwo Ds (physicalBoundaryCutoff Ds χ hχ hχc
          (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds K))) := by
    have hEqφ : EqOn φ.toFun (TestFunction.mul χT K).toFun
        (frontier (D.carrier : Set (Space (m+1)))) := by
      intro x hx
      change φ x=χ x*K x
      exact (he hx).trans (by rw [hχη hx]; rfl)
    have hFrac := physical_compact_fractionalTrace_eq_of_eqOn_frontier
      Ds φ (TestFunction.mul χT K) hEqφ
    calc
      _ = physicalBoundaryValueTwo Ds
          (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds φ)) :=
        (physicalBoundaryValueTwo_fractionalTraceTwo Ds (compactBoundaryLift Ds φ)).symm
      _ = physicalBoundaryValueTwo Ds
          (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds (TestFunction.mul χT K))) :=
        congrArg (physicalBoundaryValueTwo Ds) hFrac
      _ = _ := congrArg (physicalBoundaryValueTwo Ds)
        (physicalBoundaryCutoff_fractional_lift_product Ds χT K).symm
  have hAd (Y : H01 D.carrier) :
      IsWeightedCorrection D.carrier p γ a (h01Base Y) (h01Gradient Y) ↔
        singularH10Admissible (p := p) Ds γ a 0 (toNativeH01 Y) := by
    let q : Space (m+1) → Space (m+1) := wkpGradientCLM (toNativeH01 Y).val
    have hZero : ((0 : Lp (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) :
        Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]0 :=
      Lp.coeFn_zero (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier)
    have hSum : (fun x => (0 : Lp (Space (m+1)) (ENNReal.ofReal p)
        (domainMeasure D.carrier)) x+q x) =ᵐ[domainMeasure D.carrier]q := by
      filter_upwards [hZero] with x hx
      rw [hx,Pi.zero_apply,zero_add]
    have hEnergy : (fun x => ⟪(0 : Lp (Space (m+1)) (ENNReal.ofReal p)
        (domainMeasure D.carrier)) x+q x,WeightedCalderon.fluxDerivative p (γ x) (a x)
          ((0 : Lp (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) x+q x)⟫_ℝ)
        =ᵐ[domainMeasure D.carrier]fun x => ⟪q x,WeightedCalderon.fluxDerivative p (γ x) (a x) (q x)⟫_ℝ :=
      hSum.mono (fun x hx => congrArg (fun v : Space (m+1) =>
        ⟪v,WeightedCalderon.fluxDerivative p (γ x) (a x) v⟫_ℝ) hx)
    have hNative : singularH10Admissible (p := p) Ds γ a 0 (toNativeH01 Y) ↔
        (∀ᵐ x ∂domainMeasure D.carrier,a x=0 → q x=0) ∧
          Integrable (fun x => ⟪q x,WeightedCalderon.fluxDerivative p (γ x) (a x) (q x)⟫_ℝ)
            (domainMeasure D.carrier) := by
      constructor
      · rintro ⟨hc0,he⟩
        refine ⟨?_,he.congr hEnergy⟩
        filter_upwards [hc0,hSum] with x hx hs hax
        exact hs.symm.trans (hx hax)
      · rintro ⟨hc0,he⟩
        refine ⟨?_,he.congr hEnergy.symm⟩
        filter_upwards [hc0,hSum] with x hx hs hax
        exact hs.trans (hx hax)
    exact (weightedH01_correction_iff_native D.carrier p hp hp2 γ a
      hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable hLo Y).trans hNative.symm
  refine ⟨B,?_,?_,?_⟩
  · intro A
    exact boundaryH12FormOfNative_bounded_symmetric D A Q hSym
      ⟨(CQ : ℝ),CQ.coe_nonneg,hCQ⟩
  · intro f _hf
    exact hPos _
  · intro K
    let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds K)
    have hBK : B (fun x => K x.val) (fun x => K x.val)=Q Φ Φ := by
      simp only [B,boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq,Φ,Ds]
    constructor
    · intro H hH hMemH hSame
      have hηK : ContDiff ℝ ∞ (fun x => η x*K x) := η.contDiff.mul K.contDiff
      let HK := originalSmoothBoundaryDatum Ds hp (fun x => η x*K x) hηK
      have hHK := original_sameTrace_geometricTrace_smoothDatum Ds hp (fun x => η x*K x)
        hηK H hH ((memW1p_iff_source D.carrier p H hH).mp hMemH) hSame
      have hM0 := (memW1p_iff_source D.carrier p f0 (gradient f0)).mpr
        (originalSmoothDatumMemW1p (p := p) Ds f0 hf0)
      have hG0 := geometricTrace_originalSmoothBoundaryDatum Ds hp f0 hf0
      have hFun : reducedEnergyQuotient D.carrier p γ f0 (gradient f0) H hH=
          fun t : ℝ => (2/t^2)*
            (nonlinearBoundaryEnergy Ds hn hp γ hgammaS (F+t • HK)-
              nonlinearBoundaryEnergy Ds hn hp γ hgammaS F-
              t*nonlinearDN Ds hn hp γ hgammaS F HK) := by
        funext t
        exact reducedEnergyQuotient_eq_native D hn hp γ hγ f0 (gradient f0) hM0 F hG0
          H hH hMemH HK hHK t
      have hLim := (hCore.2.2.2.2 Φ).1
      rw [physicalBoundaryDirectionLp_originalSmoothBoundaryDatum_compact Ds hp hp2
        η.toFun η.contDiff η.hasCompactSupport K] at hLim
      rw [hFun]
      simpa only [B,boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq,Φ,Ds,HK] using! hLim
    · intro φ hφO hφEq
      have hφTrace := hTrace K φ hφEq
      have hφAd := compact_regular_collar_lift_singular_admissible Ds hp hp2 C hC γ a
        hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable hLo hHi
        O δ hδ hBand φ hφO
      obtain ⟨r,hr,hNorm0,hCost0,hCon⟩ :=
        actual_singular_physical_minimum_and_conormal D hp hp2 b.lower b.radius C δ
          b.lower_pos b.radius_pos hC hδ γ a hgammaS.aestronglyMeasurable
          hw.2.1.gradient_memLp.aestronglyMeasurable hLower hHi hBound χ hχ hχc hWindow
          Φ (compactBoundaryLift Ds φ) hφTrace hφAd
          (gradient φ.toFun) (compactBoundaryLift_gradient_ae Ds φ)
      have hNorm : Q Φ Φ=‖r‖^2 := by
        simpa only [Q,singularPhysicalDNForm] using! hNorm0
      have hCost : Q Φ Φ=weightedBoundaryCost D.carrier p γ a (gradient φ.toFun) := by
        simpa only [Q,singularPhysicalDNForm] using! hCost0
      obtain ⟨G,hG,_hz⟩ := hr.1
      obtain ⟨W,hW,hRaw,hEnergy⟩ := singular_affine_minimizer_has_H01_corrector D hp hp2
        b.lower b.radius b.lower_pos b.radius_pos γ a (gradient φ.toFun)
        hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable
        hLower hBound G r hG hr
      let Gp := physicalLpOfL2 Ds hp2 (wkpGradientCLM (compactBoundaryLift Ds φ))
      have hGp : (Gp : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]gradient φ.toFun :=
        (coeFn_physicalLpOfL2 Ds hp2 (wkpGradientCLM (compactBoundaryLift Ds φ))).trans
          (compactBoundaryLift_gradient_ae Ds φ)
      obtain ⟨W0,hW0,hW0Cost,hMin⟩ :=
        hPacket.2 χ hχ hχc hχO Φ φ hφO hφTrace
      have hOurCost : singularH10Cost Ds γ a Gp (toNativeH01 W)=Q Φ Φ :=
        (singularAffineEnergy_eq_native_cost D γ a (gradient φ.toFun) Gp hGp W).symm.trans
          (hEnergy.symm.trans hNorm.symm)
      have hW0Eq : toNativeH01 W=W0 := ((hMin (toNativeH01 W) ((hAd W).mp hW)).2).mp hOurCost
      refine ⟨r,W,hr,hW,hRaw,hBK.trans hNorm,hBK.trans hCost,
        (hBK.trans hNorm).trans hEnergy,?_,?_,?_⟩
      · intro Y hY
        have hm := hMin (toNativeH01 Y) ((hAd Y).mp hY)
        have he := singularAffineEnergy_eq_native_cost D γ a (gradient φ.toFun) Gp hGp Y
        refine ⟨?_,?_⟩
        · rw [he,hBK]
          exact hm.1
        · calc
            singularAffineEnergy D.carrier p γ a (gradient φ.toFun) Y=
                B (fun x => K x.val) (fun x => K x.val) ↔
              singularH10Cost Ds γ a Gp (toNativeH01 Y)=Q Φ Φ := by rw [he,hBK]
            _ ↔ toNativeH01 Y=W0 := hm.2
            _ ↔ Y=W := by
              constructor
              · intro heq
                have hEqN := heq.trans hW0Eq.symm
                simpa only [ofNative_toNative_H01] using! congrArg
                  (fun Z : H¹₀((D.carrier : Set (Space (m+1)))) => ofNativeH01 Z) hEqN
              · intro heq
                rw [heq]
                exact hW0Eq
      · intro U hU hUF
        have hUT := (physicalTraceTwo_eq_compact_of_sameTrace D U φ hU).trans
          ((physicalBoundaryValueTwo_fractionalTraceTwo Ds (compactBoundaryLift Ds φ)).trans hφTrace)
        have hUA := (h1_finite_weighted_gradient_iff_native_admissible D hp hp2 γ a
          hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable hLo U).mp hUF
        exact actual_singular_weighted_minimizer_of_same_physical_trace
          D hp hp2 b.lower b.radius b.lower_pos b.radius_pos γ a
          hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable
          hLower hBound (compactBoundaryLift Ds φ) (toNativeHk U)
          (hφTrace.trans hUT.symm) hφAd hUA (gradient φ.toFun) (h1Gradient U)
          (compactBoundaryLift_gradient_ae Ds φ) (h1Gradient_eq_native_ae U).symm r hr
      · intro L ψ hψO hψEq V hV hVF
        have hVT := (physicalTraceTwo_eq_compact_of_sameTrace D V ψ hV).trans
          ((physicalBoundaryValueTwo_fractionalTraceTwo Ds (compactBoundaryLift Ds ψ)).trans (hTrace L ψ hψEq))
        have hVA := (h1_finite_weighted_gradient_iff_native_admissible D hp hp2 γ a
          hgammaS.aestronglyMeasurable hw.2.1.gradient_memLp.aestronglyMeasurable hLo V).mp hVF
        obtain ⟨hInt,hVal⟩ := hCon
          (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds L))
          (toNativeHk V) (h1Gradient V) hVT hVA (h1Gradient_eq_native_ae V).symm
        refine ⟨hInt,?_⟩
        have hValQ : Q Φ (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds L))=
            ∫ x,⟪r x,linearizedSqrtAction p (γ x) (a x) (h1Gradient V x)⟫_ℝ
              ∂domainMeasure D.carrier := by
          simpa only [Q,singularPhysicalDNForm] using! hVal
        exact (show B (fun x => K x.val) (fun x => L x.val)=
          Q Φ (physicalFractionalTraceTwo Ds (compactBoundaryLift Ds L)) by
            simp only [B,boundaryH12FormOfNative,compact_ambient_boundaryH12NativeDatum_eq,Φ,Ds]).trans hValQ

end PalomarPaper
end
