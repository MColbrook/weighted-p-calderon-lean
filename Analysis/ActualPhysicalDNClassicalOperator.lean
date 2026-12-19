module
public import PhysicalClassicalDNChartAssociation
public import PhysicalSymbolQuantizationRegularity
public import ExistsActualUncutPhysicalDNClassicalSymbol

/-! Genuine classical comparison-DN operator: actual Poisson solves and true
normal chart atlas are CONSTRUCTED before all Schwartz inputs/output tests.
The displayed ordinary predicate spells out the exact weak physical DN
quantization with its actual surface density. It is a CONCLUSION, never an
assumed analytic certificate. No nonlinear collar regularity is inferred.
Codex AI; attributed native, metric, area and Fourier
proofs reused throughout. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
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

theorem exists_actual_physical_DN_classical_operator
    (D : SmoothBoundedDomain (n+1)) (hn : 2<n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (conductivityMetricField A) E) E.source)
    (χf : ContDiffBump (0:X n))
    (ζ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ))
    (hζ : tsupport ζ.toFun⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ.toFun ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (hχsmall : χf.rOut<(1/2:ℝ)) :
    let T := actualMetricParametricLayerCoefficients E.open_source
      (pullbackMetric (conductivityMetricField A) E) hG
    let a := frequencyCutoffAmplitude χf ζ.toFun
    let τ := physicalSimplePlaneLift E (fun q : X n × X n => ζ.toFun q.2) η 1
    ∃ (α : ℝ) (hUE : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
      (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM)
      (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
      (j : Fin B.N),
      letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ContDiff ℝ ∞ (B.chart j) ∧ ContDiff ℝ ∞ (B.chart j).symm ∧
      (∀ y : X n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ)))) ∧
      chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j=
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      (∀ (Y : Set (X n)),IsCompact Y → (∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈E.source) →
        let s := physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution
        let b (k : ℕ) (y ν : X n) :=
          physicalMetricTraceCoefficient E (conductivityMetricField A) T a k (ν,y)
        ∃ H : CompactClassicalAngularSymbol
          {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1 s,
          H.coefficient=homogeneousAngularCoefficient b) ∧
      PhysicalWeakDNChartQuantization D A hA hUE E ζ.toFun η B j
        (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) ∧
      ∀ f : 𝓢(X n,ℂ),
        ContDiffOn ℝ ∞
          (physicalSymbolQuantization
            (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) f)
          {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
        ∀ y∈{y | signedLayerCoordinates (y,(0:ℝ))∈E.source},
          Integrable (fun ξ : X n =>
            Complex.exp (Complex.I*(inner ℝ ξ ((2*Real.pi) • y):ℂ))*
              physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution y ((2*Real.pi) • ξ)*
                (𝓕 f) ξ) := by
  obtain ⟨α,hUE,Wr,Wi,hSymbol⟩ := exists_actual_uncut_physical_DN_classical_symbol (n := n)
    D hn A hA E hE hEi hSide hG hN χf ζ hζ η hTube hχsmall
  obtain ⟨B,j,_hChart,hBj,hBji,hParam,hV⟩ :=
    exists_actual_boundary_atlas_for_first_normal_DN_chart (n := n) D E hE hEi hBs hSide
  refine ⟨α,hUE,Wr,Wi,B,j,?_⟩
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  have hClass : ∀ Y : Set (X n),IsCompact Y →
      Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
      Nonempty (CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1
        (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution)) := by
    intro Y hY hYFace
    obtain ⟨H,_hCoeff⟩ := hSymbol Y hY (fun y hy => hYFace hy)
    exact ⟨H⟩
  have hFace : IsOpen {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} := by
    rw [←hV]
    exact isOpen_chartBoundaryParameterDomain j
  refine ⟨hBj,hBji,hParam,hV,hSymbol,?_,?_⟩
  · apply physical_classical_DN_actual_chart_association D A hA hUE E hEi
      ζ.toFun ζ.contDiff ζ.hasCompactSupport η hTube Wr Wi B j hBj hBji hParam hV
    intro Y hY hYFace
    exact hClass Y hY (fun y hy => hYFace y hy)
  · intro f
    exact ⟨physicalSymbolQuantization_contDiffOn hFace hClass f,
      physicalSymbolQuantization_frequency_integrableOn hFace hClass f⟩

end WeightedCalderon.GreenSource
