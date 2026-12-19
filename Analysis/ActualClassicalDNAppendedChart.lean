module
public import ActualPhysicalDNClassicalOperator

/-! Retain the exact appended normal chart needed to identify the SAME
physical Schwartz boundary datum in the classical and smoothing realizations.
The final source factory supplies the genuine Poisson/classical witnesses;
this helper constructs the actual chart, not an analytic replacement.
Codex AI; accepted native atlas append and actual DN association reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_classical_DN_quantization_with_actual_appended_chart
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hBs : Bornology.IsBounded E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (Wr : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.imCLM)
    (hClass : ∀ Y : Set (X n),IsCompact Y →
      Y⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source} →
      Nonempty (CompactClassicalAngularSymbol
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1
        (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution))) :
    ∃ (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
      (j : Fin B.N),
      B.chart j=E.symm.trans (physicalNormalFirstToLast n).toHomeomorph.toOpenPartialHomeomorph ∧
      (B.chart j).source=E.target ∧
      ContDiff ℝ ∞ (B.chart j) ∧ ContDiff ℝ ∞ (B.chart j).symm ∧
      (∀ y : X n,@chartBoundaryParametrization n
        (D.carrier : Set (Space (n+1))) B j y=E (signedLayerCoordinates (y,(0:ℝ)))) ∧
      @chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B j=
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ∧
      PhysicalWeakDNChartQuantization D A hA hUE E ζ η B j
        (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) := by
  obtain ⟨B,j,hChart,hBj,hBji,hParam,hV⟩ :=
    exists_actual_boundary_atlas_for_first_normal_DN_chart D E hE hEi hBs hSide
  have hSource : (B.chart j).source=E.target := by
    rw [hChart]
    ext x
    simp only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ,inter_univ]
  refine ⟨B,j,hChart,hSource,hBj,hBji,hParam,hV,?_⟩
  exact physical_classical_DN_actual_chart_association
    D A hA hUE E hEi ζ hζ hζc η hTube Wr Wi B j hBj hBji hParam hV
    (fun Y hY hYFace => hClass Y hY (fun y hy => hYFace y hy))

end WeightedCalderon.GreenSource
