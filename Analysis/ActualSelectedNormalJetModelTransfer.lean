module
public import ActualSelectedNormalChartInwardMapGerm
public import ActualNormalChartInwardGermPullbackJets
import Mathlib.Tactic
/-! Original ONE chosen inward normal family -> model ONE chosen inward
normal family in exactly the same boundary face chart. Real inward map
germs and original closed-interior metric agreement derive every true
normal covariant jet. No every-family matching, jet invariance, model
smoothness or response certificate is assumed. Codex AI, attributed
actual source chart injection, within-derivative and pullback calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def FaceRoomInwardNormalMetricJetsAgree {m : ℕ}
    (g₁ g₂ : MetricField (m+1))
    (e₁ e₂ : OpenPartialHomeomorph (X m×ℝ) (X (m+1)))
    (S : Set (X m×ℝ)) (y0 : X m) : Prop :=
  ∃ O : Set (X m),IsOpen O ∧ y0∈O ∧
    (∀ y∈O,(y,(0 : ℝ))∈S) ∧
    ∀ k y,y∈O →
      iteratedFDerivWithin ℝ k
        (fun q => pullbackMetric g₁ (ambientNormalChart e₁) (signedLayerCoordinates q))
        (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q => pullbackMetric g₂ (ambientNormalChart e₂) (signedLayerCoordinates q))
        (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1))

theorem actual_selected_normal_metric_jets_transfer_of_same_endpoints
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1))
    [B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))]
    (g₁ g₂ G₁ G₂ : MetricField (m+1))
    (V : Set (X (m+1))) (hV : IsOpen V)
    (hΓV : frontier (D.carrier : Set (X (m+1)))⊆V)
    (hEq₁ : EqOn g₁ G₁ (closure (D.carrier : Set (X (m+1)))∩V))
    (hEq₂ : EqOn g₂ G₂ (closure (D.carrier : Set (X (m+1)))∩V))
    (F₁ F₂ H₁ H₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1))
    {r₁ r₂ : ℝ}
    (hF₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (hF₂ : GeodesicFlowOn (fun _ => g₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₂ F₂)
    (x : frontier (D.carrier : Set (X (m+1))))
    (P : SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (Q : SourceNormalChartPair (A := B) G₁ G₂ H₁ H₂ x)
    (hIndex : Q.chartIndex=P.chartIndex) (δ : ℝ) (hδ : 0<δ)
    (hEnd₁ : ∀ y : frontier (D.carrier : Set (X (m+1))),∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₁ G₁ (y,t))
    (hEnd₂ : ∀ y : frontier (D.carrier : Set (X (m+1))),∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₂ G₂ (y,t))
    (hOriginal : FaceRoomInwardNormalMetricJetsAgree g₁ g₂ P.e₁ P.e₂ P.S
      (flatProjection (B.chart P.chartIndex (x : X (m+1))))) :
    FaceRoomInwardNormalMetricJetsAgree G₁ G₂ Q.e₁ Q.e₂ Q.S
      (flatProjection (B.chart Q.chartIndex (x : X (m+1)))) := by
  obtain ⟨W,hW,hyW,hWSS,hMaps₁,hMaps₂⟩ :=
    actual_selected_normal_charts_inward_map_germ_of_same_endpoints
      g₁ g₂ G₁ G₂ F₁ F₂ H₁ H₂ x P Q hIndex δ hδ hEnd₁ hEnd₂
  let y0 := flatProjection (B.chart P.chartIndex (x : X (m+1)))
  have hPoint₁ : P.e₁ (y0,0)=(x : X (m+1)) := by
    change P.e₁ (sourceFrontierFaceCoordinates P.chartIndex (x,0))=_
    rw [←P.endpoint₁ (x,0) P.mem_N]
    exact sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ x
  have hPoint₂ : P.e₂ (y0,0)=(x : X (m+1)) := by
    change P.e₂ (sourceFrontierFaceCoordinates P.chartIndex (x,0))=_
    rw [←P.endpoint₂ (x,0) P.mem_N]
    exact sourceBoundarySharedNormalEndpoint_rest g₂ hF₂ x
  let W' := W∩(P.e₁ ⁻¹' V∩P.e₂ ⁻¹' V)
  have hW' : IsOpen W' := hW.inter
    ((hV.preimage P.smooth₁.continuous).inter (hV.preimage P.smooth₂.continuous))
  have hyW' : (y0,(0 : ℝ))∈W' := by
    refine ⟨hyW,?_,?_⟩
    · change P.e₁ (y0,0)∈V
      rw [hPoint₁]
      exact hΓV x.property
    · change P.e₂ (y0,0)∈V
      rw [hPoint₂]
      exact hΓV x.property
  have hModel₁ : ∀ q∈W'∩upperJetHalfSpace (X m),g₁ (P.e₁ q)=G₁ (Q.e₁ q) := by
    intro q hq
    rw [←hMaps₁ ⟨hq.1.1,hq.2⟩]
    exact hEq₁ ⟨actual_normal_chart_maps_closed_inward_halfspace
      (D.carrier : Set (X (m+1))) P.e₁ P.side₁
      ⟨P.source₁ (hWSS hq.1.1).1,hq.2⟩,hq.1.2.1⟩
  have hModel₂ : ∀ q∈W'∩upperJetHalfSpace (X m),g₂ (P.e₂ q)=G₂ (Q.e₂ q) := by
    intro q hq
    rw [←hMaps₂ ⟨hq.1.1,hq.2⟩]
    exact hEq₂ ⟨actual_normal_chart_maps_closed_inward_halfspace
      (D.carrier : Set (X (m+1))) P.e₂ P.side₂
      ⟨P.source₂ (hWSS hq.1.1).1,hq.2⟩,hq.1.2.2⟩
  obtain ⟨O,hO,hyO,hOS,hJ⟩ := hOriginal
  let O' := O∩(fun y : X m => (y,(0 : ℝ))) ⁻¹' W'
  refine ⟨O',hO.inter (hW'.preimage (continuous_id.prodMk continuous_const)),?_,?_,?_⟩
  · simpa only [hIndex] using (show y0∈O' from ⟨hyO,hyW'⟩)
  · intro y hy
    exact (hWSS hy.2.1).2
  · intro k y hy
    have hz : (y,(0 : ℝ))∈W'∩upperJetHalfSpace (X m) :=
      ⟨hy.2,mem_univ _,le_rfl⟩
    have hj₁ := actual_covariant_normal_metric_jets_eq_of_inward_chart_germ
      P.e₁ Q.e₁ P.smooth₁ Q.smooth₁ W' hW'
      (fun q hq => hMaps₁ ⟨hq.1.1,hq.2⟩) g₁ G₁ hModel₁ (y,0) hz k
    have hj₂ := actual_covariant_normal_metric_jets_eq_of_inward_chart_germ
      P.e₂ Q.e₂ P.smooth₂ Q.smooth₂ W' hW'
      (fun q hq => hMaps₂ ⟨hq.1.1,hq.2⟩) g₂ G₂ hModel₂ (y,0) hz k
    rw [←hj₁,←hj₂]
    exact hJ k y hy.1

end WeightedCalderon.GreenSource
