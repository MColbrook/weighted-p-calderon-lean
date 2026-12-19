module
public import RelativeRegularBoundaryMetricGlobalModel
public import ActualChosenNormalFamilyModelFactory
import Mathlib.Tactic
/-! Transparent actual original inward-normal families. The ambient metrics
are smooth representatives of the ORIGINAL relative boundary metrics on the
true closed interior. The genuine geodesic flows and actual same-face local
inverse charts describe the normal coordinates, not any response or desired
paste. A family without jet matching is CONSTRUCTED from the actual relative
smooth/SPD metric hypotheses. Full matching asks for ONE such family.
Ambient-representative independence is proved separately, not assumed.
Codex AI, actual compact extension/normal charts reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

structure OriginalInwardMetricNormalFamily
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1)) where
  room : Set (X (m+1))
  room_open : IsOpen room
  frontier_subset : frontier (D.carrier : Set (X (m+1)))⊆room
  model₁ : MetricField (m+1)
  model₂ : MetricField (m+1)
  model_smooth₁ : SmoothMetric univ model₁
  model_smooth₂ : SmoothMetric univ model₂
  model_original₁ : EqOn model₁ g₁ (closure (D.carrier : Set (X (m+1)))∩room)
  model_original₂ : EqOn model₂ g₂ (closure (D.carrier : Set (X (m+1)))∩room)
  atlas : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))
  chart_smooth : ∀ i : Fin atlas.N,ContDiff ℝ ∞ (fun z => atlas.chart i z)
  inverse_chart_smooth : ∀ i : Fin atlas.N,ContDiff ℝ ∞ (fun z => (atlas.chart i).symm z)
  radius₁ : ℝ
  radius₂ : ℝ
  radius_pos₁ : 0<radius₁
  radius_pos₂ : 0<radius₂
  flow₁ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)
  flow₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)
  flow_law₁ : GeodesicFlowOn (fun _ => model₁)
    (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) radius₁ flow₁
  flow_law₂ : GeodesicFlowOn (fun _ => model₂)
    (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) radius₂ flow₂
  pair : ∀ x : frontier (D.carrier : Set (X (m+1))),
    SourceNormalChartPair (A := atlas) model₁ model₂ flow₁ flow₂ x

def OneOriginalInwardNormalMetricJetsAgree
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1)) : Prop :=
  ∃ F : OriginalInwardMetricNormalFamily D g₁ g₂,
    letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := F.atlas
    ∀ x : frontier (D.carrier : Set (X (m+1))),
      FaceRoomInwardNormalMetricJetsAgree g₁ g₂ (F.pair x).e₁ (F.pair x).e₂ (F.pair x).S
        (flatProjection (F.atlas.chart (F.pair x).chartIndex (x : X (m+1))))

theorem exists_actual_original_inward_metric_normal_family
    (D : SmoothBoundedDomain (m+1))
    (O : Set (X (m+1))) (hO : IsOpen O)
    (hΓO : frontier (D.carrier : Set (X (m+1)))⊆O)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : ∀ i j,ContDiffOn ℝ ∞ (fun x => g₁ x i j)
      (closure (D.carrier : Set (X (m+1)))∩O))
    (hg₂ : ∀ i j,ContDiffOn ℝ ∞ (fun x => g₂ x i j)
      (closure (D.carrier : Set (X (m+1)))∩O))
    (hSym₁ : ∀ x∈closure (D.carrier : Set (X (m+1)))∩O,(g₁ x).IsSymm)
    (hSym₂ : ∀ x∈closure (D.carrier : Set (X (m+1)))∩O,(g₂ x).IsSymm)
    (hPos₁ : ∀ x∈frontier (D.carrier : Set (X (m+1))),(g₁ x).PosDef)
    (hPos₂ : ∀ x∈frontier (D.carrier : Set (X (m+1))),(g₂ x).PosDef) :
    ∃ F : OriginalInwardMetricNormalFamily D g₁ g₂,F.room⊆O := by
  obtain ⟨V₁,G₁,hV₁,hΓ₁,hVO₁,hG₁,hEq₁⟩ :=
    exists_actual_global_smooth_metric_model_of_relative_boundary_metric
      D O hO hΓO g₁ hg₁ hSym₁ hPos₁
  obtain ⟨V₂,G₂,hV₂,hΓ₂,hVO₂,hG₂,hEq₂⟩ :=
    exists_actual_global_smooth_metric_model_of_relative_boundary_metric
      D O hO hΓO g₂ hg₂ hSym₂ hPos₂
  obtain ⟨B,he,hs⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := B
  obtain ⟨r₁,F₁,hr₁,hF₁⟩ := exists_source_shared_boundary_geodesic_flow D G₁ hG₁
  obtain ⟨r₂,F₂,hr₂,hF₂⟩ := exists_source_shared_boundary_geodesic_flow D G₂ hG₂
  have hPairs : ∀ x : frontier (D.carrier : Set (X (m+1))),
      Nonempty (SourceNormalChartPair (A := B) G₁ G₂ F₁ F₂ x) := by
    intro x
    obtain ⟨i,hxi⟩ := exists_chart_source_of_mem_frontier x.property
    exact exists_source_paired_normal_chart i (he i) (hs i) G₁ G₂ hG₁ hG₂
      hF₁ hF₂ hr₁ hr₂ x hxi
  refine ⟨{
    room := V₁∩V₂
    room_open := hV₁.inter hV₂
    frontier_subset := fun x hx => ⟨hΓ₁ hx,hΓ₂ hx⟩
    model₁ := G₁
    model₂ := G₂
    model_smooth₁ := hG₁
    model_smooth₂ := hG₂
    model_original₁ := fun x hx => hEq₁ ⟨hx.1,hx.2.1⟩
    model_original₂ := fun x hx => hEq₂ ⟨hx.1,hx.2.2⟩
    atlas := B
    chart_smooth := he
    inverse_chart_smooth := hs
    radius₁ := r₁
    radius₂ := r₂
    radius_pos₁ := hr₁
    radius_pos₂ := hr₂
    flow₁ := F₁
    flow₂ := F₂
    flow_law₁ := hF₁
    flow_law₂ := hF₂
    pair := fun x => Classical.choice (hPairs x)
  },fun x hx => hVO₁ hx.1⟩

theorem actual_original_inward_family_normal_metric_blocks
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1))
    (F : OriginalInwardMetricNormalFamily D g₁ g₂)
    (x : frontier (D.carrier : Set (X (m+1)))) :
    letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := F.atlas
    (∀ q∈(F.pair x).e₁.source∩
        (upperJetHalfSpace (X m)∩(F.pair x).e₁ ⁻¹' F.room),
      metricPair g₁ ((F.pair x).e₁ q)
        (fderiv ℝ (F.pair x).e₁ q (0,1))
        (fderiv ℝ (F.pair x).e₁ q (0,1))=1 ∧
      ∀ v : X m,metricPair g₁ ((F.pair x).e₁ q)
        (fderiv ℝ (F.pair x).e₁ q (0,1))
        (fderiv ℝ (F.pair x).e₁ q (v,0))=0) ∧
    (∀ q∈(F.pair x).e₂.source∩
        (upperJetHalfSpace (X m)∩(F.pair x).e₂ ⁻¹' F.room),
      metricPair g₂ ((F.pair x).e₂ q)
        (fderiv ℝ (F.pair x).e₂ q (0,1))
        (fderiv ℝ (F.pair x).e₂ q (0,1))=1 ∧
      ∀ v : X m,metricPair g₂ ((F.pair x).e₂ q)
        (fderiv ℝ (F.pair x).e₂ q (0,1))
        (fderiv ℝ (F.pair x).e₂ q (v,0))=0) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := F.atlas
  exact ⟨actual_model_normal_block_reads_original_on_inward_core
      (D.carrier : Set (X (m+1))) F.room F.model₁ g₁ F.model_original₁
      (F.pair x).e₁ (F.pair x).side₁ (F.pair x).normal₁,
    actual_model_normal_block_reads_original_on_inward_core
      (D.carrier : Set (X (m+1))) F.room F.model₂ g₂ F.model_original₂
      (F.pair x).e₂ (F.pair x).side₂ (F.pair x).normal₂⟩

end WeightedCalderon.GreenSource
