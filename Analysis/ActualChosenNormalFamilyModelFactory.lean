module
public import ActualSelectedNormalJetModelTransfer
import Mathlib.Tactic
/-! ONE given original normal family suffices. The model family is genuinely
constructed in the SAME boundary chart at every foot, and all model inward
metric jets follow from actual same-time geodesic uniqueness and true
within-germ pullback identities. The hypothesis is NOT universal over normal
charts or ambient representatives. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_model_normal_family_of_one_original_normal_family
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1))
    [B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))]
    (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
    (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
    (g₁ g₂ G₁ G₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hG₁ : SmoothMetric univ G₁) (hG₂ : SmoothMetric univ G₂)
    (V : Set (X (m+1))) (hV : IsOpen V)
    (hΓV : frontier (D.carrier : Set (X (m+1)))⊆V)
    (hEq₁ : EqOn g₁ G₁ (closure (D.carrier : Set (X (m+1)))∩V))
    (hEq₂ : EqOn g₂ G₂ (closure (D.carrier : Set (X (m+1)))∩V))
    (F₁ F₂ H₁ H₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1))
    {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (hR₁ : 0<R₁) (hR₂ : 0<R₂)
    (hF₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (hF₂ : GeodesicFlowOn (fun _ => g₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₂ F₂)
    (hH₁ : GeodesicFlowOn (fun _ => G₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) R₁ H₁)
    (hH₂ : GeodesicFlowOn (fun _ => G₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) R₂ H₂)
    (P : ∀ x : frontier (D.carrier : Set (X (m+1))),
      SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (hOriginal : ∀ x : frontier (D.carrier : Set (X (m+1))),
      FaceRoomInwardNormalMetricJetsAgree g₁ g₂ (P x).e₁ (P x).e₂ (P x).S
        (flatProjection (B.chart (P x).chartIndex (x : X (m+1))))) :
    ∃ Q : ∀ x : frontier (D.carrier : Set (X (m+1))),
        SourceNormalChartPair (A := B) G₁ G₂ H₁ H₂ x,
      (∀ x,(Q x).chartIndex=(P x).chartIndex) ∧
      ∀ x : frontier (D.carrier : Set (X (m+1))),
        FaceRoomInwardNormalMetricJetsAgree G₁ G₂ (Q x).e₁ (Q x).e₂ (Q x).S
          (flatProjection (B.chart (Q x).chartIndex (x : X (m+1)))) := by
  obtain ⟨δ₁,hδ₁,hEnd₁⟩ :=
    exists_actual_inward_normal_endpoint_model_independence D he hs
      g₁ G₁ hg₁ hG₁ V hV hΓV hEq₁ F₁ H₁ hr₁ hR₁ hF₁ hH₁
  obtain ⟨δ₂,hδ₂,hEnd₂⟩ :=
    exists_actual_inward_normal_endpoint_model_independence D he hs
      g₂ G₂ hg₂ hG₂ V hV hΓV hEq₂ F₂ H₂ hr₂ hR₂ hF₂ hH₂
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  have hEnd₁' : ∀ y : frontier (D.carrier : Set (X (m+1))),∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₁ G₁ (y,t) :=
    fun y t ht => hEnd₁ y t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hEnd₂' : ∀ y : frontier (D.carrier : Set (X (m+1))),∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₂ G₂ (y,t) :=
    fun y t ht => hEnd₂ y t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  have hChoice (x : frontier (D.carrier : Set (X (m+1)))) :
      ∃ Q : SourceNormalChartPair (A := B) G₁ G₂ H₁ H₂ x,
        Q.chartIndex=(P x).chartIndex := by
    apply exists_source_paired_normal_chart_with_prescribed_index
      (P x).chartIndex (he _) (hs _) G₁ G₂ hG₁ hG₂ hH₁ hH₂ hR₁ hR₂ x
    exact (P x).chart_domain (P x).mem_N
  let Q := fun x => Classical.choose (hChoice x)
  have hIndex : ∀ x,(Q x).chartIndex=(P x).chartIndex :=
    fun x => Classical.choose_spec (hChoice x)
  refine ⟨Q,hIndex,?_⟩
  intro x
  exact actual_selected_normal_metric_jets_transfer_of_same_endpoints
    D g₁ g₂ G₁ G₂ V hV hΓV hEq₁ hEq₂ F₁ F₂ H₁ H₂ hF₁ hF₂
    x (P x) (Q x) (hIndex x) δ hδ hEnd₁' hEnd₂' (hOriginal x)

end WeightedCalderon.GreenSource
