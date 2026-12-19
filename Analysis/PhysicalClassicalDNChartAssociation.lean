module
public import PhysicalWeakDNChartQuantization
public import SchwartzPhysicalH1Representative

/-! A mathematical composition lemma identifying the SAME H1 Schwartz input
states before EVERY compact output test. Its explicit classical-symbol
hypothesis is discharged in the final SOURCE-CONSTRUCTED factory. Genuine
base-coordinate injectivity identifies the two actual H1 lifts. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions Sobolev ENNReal SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physical_classical_DN_actual_chart_association
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (Wr : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.imCLM)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (j : Fin B.N) (hBj : ContDiff ℝ ∞ (B.chart j)) (hBji : ContDiff ℝ ∞ (B.chart j).symm)
    (hParam : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ∀ y : Space n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ))))
    (hV : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j=
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (hSymbol : ∀ Y : Set (X n),IsCompact Y →
      (∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈E.source) →
      Nonempty (CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1
        (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution))) :
    PhysicalWeakDNChartQuantization D A hA hUE E ζ η B j
      (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) := by
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  unfold PhysicalWeakDNChartQuantization
  intro f
  have hLift : ∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
      ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
      ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) := by
    simpa only using!
      (exists_physical_schwartz_H1_representatives (n := n) D E hEi ζ hζ hζc η hTube f)
  obtain ⟨Ur,Ui,hUr,hUi⟩ := hLift
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro ρ hρ hρc hρV
  obtain ⟨χ,hχ,hχρ⟩ := exists_chartCompactPhysicalTest j hBj hBji ρ hρ hρc hρV
  obtain ⟨hm,hmc,hmρ⟩ :=
    smooth_compact_localized_chartBoundaryJacobian j hBji ρ hρ hρc hρV
  let Y := tsupport (fun y => ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y)
  obtain ⟨H⟩ := hSymbol Y hmc (fun y hy => by
    have hv := hρV (hmρ hy)
    rwa [hV] at hv)
  have HH : CompactClassicalAngularSymbol
      (chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j) Y 1
      (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) := by
    rw [hV]
    exact H
  obtain ⟨Vr,Vi,hVr,hVi,hQuant⟩ := actual_uncut_physical_DN_chart_quantization (n := n)
    D A hA hUE E hEi ζ hζ hζc η hTube Wr Wi
      B j hBji hParam ρ hρ hρc hρV χ hχ hχρ HH f
  have hR : Vr=Ur := by
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    exact Lp.ext (hVr.trans hUr.symm)
  have hI : Vi=Ui := by
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    exact Lp.ext (hVi.trans hUi.symm)
  rw [hR,hI] at hQuant
  exact ⟨χ,hχ,hχρ,hQuant⟩

end WeightedCalderon.GreenSource
