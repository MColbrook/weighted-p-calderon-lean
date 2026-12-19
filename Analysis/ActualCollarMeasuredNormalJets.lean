module
public import SourcePairedMeasuredNormalJets
public import ActualCollarMeasuredNormalChart
public import SourceSharedCovariantNormalJets
import Mathlib.Tactic

/-! The literal physical wave-rapidity data give actual native covariant jets
for the EXACT source shared-flow paired charts. The measured-chart target
restriction preserves the global forward function, so no old existential
normal charts or desired jet equality is supplied. A genuine open face patch
inside the actual common source room is constructed.
Uniformly smooth SPD coefficient and wave-rapidity hypotheses remain explicit;
this is not an original degenerate nonlinear DATA implication.
Assembly: Codex AI; attributed measured coefficient,
coordinate jet, source geodesic and target-restriction proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open WeightedCalderon.InterfaceGluing
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem actual_shared_collar_normal_jets_of_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y))
    (he : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i) z))
    (hs : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
    (A₁ A₂ : MetricField (m+1))
    (hA₁ : SmoothMetric univ A₁) (hA₂ : SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂)
    (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) {r₁ r₂ : ℝ}
    (hFlow₁ : GeodesicFlowOn (fun _ => conductivityMetricField A₁)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set Y)) r₁ F₁)
    (hFlow₂ : GeodesicFlowOn (fun _ => conductivityMetricField A₂)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set Y)) r₂ F₂)
    (x : frontier (D.carrier : Set Y))
    (P : SourceNormalChartPair (A := B)
      (conductivityMetricField A₁) (conductivityMetricField A₂) F₁ F₂ x) :
    ∃ O : Set (X m),IsOpen O ∧
      flatProjection ((B.chart P.chartIndex) (x : Y)) ∈ O ∧
      (∀ y ∈ O,(y,(0 : ℝ)) ∈ P.S) ∧
      ∀ (k : ℕ) (y : X m),y ∈ O →
        iteratedFDerivWithin ℝ k
          (fun q : X m × ℝ => pullbackMetric (conductivityMetricField A₁)
            (ambientNormalChart P.e₁) (signedLayerCoordinates q))
          (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k
          (fun q : X m × ℝ => pullbackMetric (conductivityMetricField A₂)
            (ambientNormalChart P.e₂) (signedLayerCoordinates q))
          (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y) := B
  let p : X m := flatProjection ((B.chart P.chartIndex) (x : Y))
  have hpS : (p,(0 : ℝ)) ∈ P.S := by
    rw [← P.coordinate_image]
    exact ⟨(x,0),P.mem_N,rfl⟩
  have hxChart : (x : Y) ∈ (B.chart P.chartIndex).source := P.chart_domain P.mem_N
  have hCenter₁ : P.e₁ (p,0)=(x : Y) :=
    (P.endpoint₁ (x,0) P.mem_N).symm.trans
      (sourceBoundarySharedNormalEndpoint_rest (conductivityMetricField A₁) hFlow₁ x)
  have hCenter₂ : P.e₂ (p,0)=(x : Y) :=
    (P.endpoint₂ (x,0) P.mem_N).symm.trans
      (sourceBoundarySharedNormalEndpoint_rest (conductivityMetricField A₂) hFlow₂ x)
  obtain ⟨Ψ₁,hEq₁,hq₁,hT₁,hΨ₁,hΨi₁,hG₁,hN₁,hSide₁,hFace₁⟩ :=
    exists_measured_chart_of_actual_product_normal D B P.chartIndex (x : Y) hxChart
      (conductivityMetricField A₁) (smoothMetric_conductivity A₁ hA₁.1 hA₁.2)
      P.e₁ P.smooth₁ P.inverse_smooth₁ (P.source₁ hpS) hCenter₁ P.normal₁ P.side₁
      (fun y hy => P.face₁ hy)
  obtain ⟨Ψ₂,hEq₂,hq₂,hT₂,hΨ₂,hΨi₂,hG₂,hN₂,hSide₂,hFace₂⟩ :=
    exists_measured_chart_of_actual_product_normal D B P.chartIndex (x : Y) hxChart
      (conductivityMetricField A₂) (smoothMetric_conductivity A₂ hA₂.1 hA₂.2)
      P.e₂ P.smooth₂ P.inverse_smooth₂ (P.source₂ hpS) hCenter₂ P.normal₂ P.side₂
      (fun y hy => P.face₂ hy)
  obtain ⟨V,hV,hpV,hF₁,hF₂,hJ⟩ :=
    given_actual_physical_normal_jets_of_wave_rapid D hn B he hs P.chartIndex (x : Y)
      hxChart x.property A₁ A₂ hA₁ hA₂ hEll₁ hEll₂ hRapid Ψ₁ Ψ₂ hq₁ hq₂ hT₁ hT₂
      hΨ₁ hΨi₁ hΨ₂ hΨi₂ hG₁ hG₂ hN₁ hN₂ hSide₁ hSide₂ hFace₁ hFace₂
  have hNative := signed_metric_unreflected_lower_normal_jets_eq Ψ₁.open_source Ψ₂.open_source
    (pullbackMetric (conductivityMetricField A₁) Ψ₁)
    (pullbackMetric (conductivityMetricField A₂) Ψ₂) hG₁ hG₂ V hF₁ hF₂ hJ
  let O : Set (X m) := V ∩ (fun y : X m => (y,(0 : ℝ))) ⁻¹' P.S
  have hO : IsOpen O :=
    hV.inter (P.open_S.preimage (continuous_id.prodMk continuous_const))
  refine ⟨O,hO,⟨hpV,hpS⟩,(fun _ hy => hy.2),?_⟩
  intro k y hy
  simpa only [hEq₁,hEq₂] using hNative k y hy.1

end WeightedCalderon.GreenSource
