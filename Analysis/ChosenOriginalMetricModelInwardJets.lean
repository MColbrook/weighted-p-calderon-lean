module
public import RelativeNormalMetricModelJets
public import SourcePairedNormalCharts
/-! Transfer the ORIGINAL inward jets in ONE selected actual normal family
to its smooth ambient metric models. Only equality on the true closed
interior is used; the face room is genuinely shrunk inside both matching
rooms. This does not assert invariance between unrelated normal families.
Codex AI, reusing actual within-germ jet equality. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open CalderonPatch.BoundaryLayer
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_chosen_model_inward_jets_of_original_inward_jets
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
    (g₁ g₂ G₁ G₂ : MetricField (m+1))
    (V₁ V₂ : Set (X (m+1))) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hΓ₁ : frontier (D.carrier : Set (X (m+1)))⊆V₁)
    (hΓ₂ : frontier (D.carrier : Set (X (m+1)))⊆V₂)
    (hEq₁ : EqOn G₁ g₁ (closure (D.carrier : Set (X (m+1)))∩V₁))
    (hEq₂ : EqOn G₂ g₂ (closure (D.carrier : Set (X (m+1)))∩V₂))
    (F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1))
    {r₁ r₂ : ℝ}
    (hF₁ : GeodesicFlowOn (fun _ => G₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (hF₂ : GeodesicFlowOn (fun _ => G₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₂ F₂)
    (P : ∀ x : frontier (D.carrier : Set (X (m+1))),
      SourceNormalChartPair (A := B) G₁ G₂ F₁ F₂ x)
    (hJets : ∀ x : frontier (D.carrier : Set (X (m+1))),
      ∃ O : Set (X m),IsOpen O ∧
        flatProjection ((B.chart (P x).chartIndex) (x : X (m+1)))∈O ∧
        (∀ y∈O,(y,(0 : ℝ))∈(P x).S) ∧
        ∀ k y,y∈O →
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric g₁ (ambientNormalChart (P x).e₁)
              (signedLayerCoordinates q))
            (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric g₂ (ambientNormalChart (P x).e₂)
              (signedLayerCoordinates q))
            (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1))) :
    ∀ x : frontier (D.carrier : Set (X (m+1))),
      ∃ O : Set (X m),IsOpen O ∧
        flatProjection ((B.chart (P x).chartIndex) (x : X (m+1)))∈O ∧
        (∀ y∈O,(y,(0 : ℝ))∈(P x).S) ∧
        ∀ k y,y∈O →
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric G₁ (ambientNormalChart (P x).e₁)
              (signedLayerCoordinates q))
            (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric G₂ (ambientNormalChart (P x).e₂)
              (signedLayerCoordinates q))
            (upperJetHalfSpace (X m)) (y,0) (fun _ => (0,1)) := by
  intro x
  let p := P x
  let y0 := flatProjection (B.chart p.chartIndex (x : X (m+1)))
  obtain ⟨O,hO,hyO,hOS,hJ⟩ := hJets x
  have hPoint₁ : p.e₁ (y0,0)=(x : X (m+1)) := by
    change p.e₁ (sourceFrontierFaceCoordinates p.chartIndex (x,0))=_
    rw [←p.endpoint₁ (x,0) p.mem_N]
    exact sourceBoundarySharedNormalEndpoint_rest G₁ hF₁ x
  have hPoint₂ : p.e₂ (y0,0)=(x : X (m+1)) := by
    change p.e₂ (sourceFrontierFaceCoordinates p.chartIndex (x,0))=_
    rw [←p.endpoint₂ (x,0) p.mem_N]
    exact sourceBoundarySharedNormalEndpoint_rest G₂ hF₂ x
  let W := O∩((fun y : X m => p.e₁ (y,0)) ⁻¹' V₁∩
    (fun y : X m => p.e₂ (y,0)) ⁻¹' V₂)
  have hW : IsOpen W := hO.inter
    ((hV₁.preimage (p.smooth₁.continuous.comp (continuous_id.prodMk continuous_const))).inter
      (hV₂.preimage (p.smooth₂.continuous.comp (continuous_id.prodMk continuous_const))))
  refine ⟨W,hW,⟨hyO,?_,?_⟩,(fun y hy => hOS y hy.1),?_⟩
  · change p.e₁ (y0,0)∈V₁
    rw [hPoint₁]
    exact hΓ₁ x.property
  · change p.e₂ (y0,0)∈V₂
    rw [hPoint₂]
    exact hΓ₂ x.property
  · intro k y hy
    have hyS := hOS y hy.1
    rw [actual_covariant_metric_model_inward_jets_eq
      (D.carrier : Set (X (m+1))) V₁ hV₁ G₁ g₁ hEq₁
      p.e₁ p.smooth₁ p.side₁ y (p.source₁ hyS) hy.2.1 k,
      actual_covariant_metric_model_inward_jets_eq
      (D.carrier : Set (X (m+1))) V₂ hV₂ G₂ g₂ hEq₂
      p.e₂ p.smooth₂ p.side₂ y (p.source₂ hyS) hy.2.2 k]
    exact hJ k y hy.1

end WeightedCalderon.GreenSource
