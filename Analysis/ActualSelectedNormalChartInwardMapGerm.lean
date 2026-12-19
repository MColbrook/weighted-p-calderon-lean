module
public import ActualInwardNormalEndpointModelIndependence
public import SourcePairedNormalPrescribedIndex
public import RelativeNormalMetricModelJets
import Mathlib.Tactic
/-! Exact SAME-face chart germs from actual normal endpoint agreement.
The two endpoint representations, coordinate image equalities and genuine
face-coordinate injection identify the true frontier foot, not just its
physical label. No local chart-map/germ certificate is assumed.
Codex AI; actual source parameter calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_selected_normal_charts_inward_map_germ_of_same_endpoints
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
    [B : Boundary.C1ExtensionAtlas (m+1) Ω]
    (g₁ g₂ G₁ G₂ : MetricField (m+1))
    (F₁ F₂ H₁ H₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1))
    (x : frontier Ω)
    (P : SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (Q : SourceNormalChartPair (A := B) G₁ G₂ H₁ H₂ x)
    (hIndex : Q.chartIndex=P.chartIndex)
    (δ : ℝ) (hδ : 0<δ)
    (hEnd₁ : ∀ y : frontier Ω,∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₁ G₁ (y,t))
    (hEnd₂ : ∀ y : frontier Ω,∀ t∈Icc (0 : ℝ) δ,
      sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (y,t)=
        sourceBoundarySharedNormalEndpoint (A := B) H₂ G₂ (y,t)) :
    ∃ W : Set (X m×ℝ),IsOpen W ∧
      (flatProjection (B.chart P.chartIndex (x : X (m+1))),(0 : ℝ))∈W ∧
      W⊆P.S∩Q.S ∧
      EqOn P.e₁ Q.e₁ (W∩upperJetHalfSpace (X m)) ∧
      EqOn P.e₂ Q.e₂ (W∩upperJetHalfSpace (X m)) := by
  let y0 := flatProjection (B.chart P.chartIndex (x : X (m+1)))
  have hp0 : (y0,(0 : ℝ))∈P.S := by
    rw [←P.coordinate_image]
    exact mem_image_of_mem _ P.mem_N
  have hq0 : (y0,(0 : ℝ))∈Q.S := by
    rw [←Q.coordinate_image]
    refine ⟨(x,0),Q.mem_N,?_⟩
    change (flatProjection (B.chart Q.chartIndex (x : X (m+1))),0)=(y0,0)
    simp only [hIndex,y0]
  let W := (P.S∩Q.S)∩{z : X m×ℝ | z.2<δ}
  have hW : IsOpen W :=
    (P.open_S.inter Q.open_S).inter (isOpen_lt continuous_snd continuous_const)
  refine ⟨W,hW,⟨⟨hp0,hq0⟩,hδ⟩,(fun z hz => hz.1),?_,?_⟩
  all_goals
    intro z hz
    obtain ⟨p,hp,hpC⟩ := (show z∈sourceFrontierFaceCoordinates P.chartIndex '' P.N from
      P.coordinate_image.symm ▸ hz.1.1.1)
    obtain ⟨q,hq,hqC⟩ := (show z∈sourceFrontierFaceCoordinates Q.chartIndex '' Q.N from
      Q.coordinate_image.symm ▸ hz.1.1.2)
    have hqD : q∈sourceFrontierChartDomain P.chartIndex := by
      simpa only [hIndex] using Q.chart_domain hq
    have hC : sourceFrontierFaceCoordinates P.chartIndex p=
        sourceFrontierFaceCoordinates P.chartIndex q := by
      simpa only [hIndex] using hpC.trans hqC.symm
    have hpq : p=q :=
      sourceFrontierFaceCoordinates_injOn P.chartIndex (P.chart_domain hp) hqD hC
    have ht : p.2=z.2 := congrArg Prod.snd hpC
    have hTime : p.2∈Icc (0 : ℝ) δ := by
      rw [ht]
      exact ⟨hz.2.2,hz.1.2.le⟩
  · calc
      P.e₁ z=sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ p := by
        rw [←hpC]
        exact (P.endpoint₁ p hp).symm
      _ = sourceBoundarySharedNormalEndpoint (A := B) H₁ G₁ p := hEnd₁ p.1 p.2 hTime
      _ = Q.e₁ z := by
        rw [hpq,Q.endpoint₁ q hq,hqC]
  · calc
      P.e₂ z=sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ p := by
        rw [←hpC]
        exact (P.endpoint₂ p hp).symm
      _ = sourceBoundarySharedNormalEndpoint (A := B) H₂ G₂ p := hEnd₂ p.1 p.2 hTime
      _ = Q.e₂ z := by
        rw [hpq,Q.endpoint₂ q hq,hqC]

end WeightedCalderon.GreenSource
