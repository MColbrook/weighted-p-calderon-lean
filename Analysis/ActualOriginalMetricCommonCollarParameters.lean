module
public import ActualOriginalMetricCommonCollarFactory
import Mathlib.Tactic
/-! The actual same chosen-family collar retains BOTH genuine product-strip homeomorphisms.
This is an output strengthening of the attributed checked collar construction.
No new geometric assumption or chart choice is introduced. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables MeasureTheory
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Sobolev ENNReal Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_original_metric_common_collar_with_parameter_homeomorphs
    (D : SmoothBoundedDomain (m+1)) (gOriginal₁ gOriginal₂ : MetricField (m+1))
    (F : OriginalInwardMetricNormalFamily D gOriginal₁ gOriginal₂)
    (hOriginalJets : letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := F.atlas;
      ∀ x : frontier (D.carrier : Set (X (m+1))),
        FaceRoomInwardNormalMetricJetsAgree gOriginal₁ gOriginal₂
          (F.pair x).e₁ (F.pair x).e₂ (F.pair x).S
          (SobolevSpace.Boundary.Geometry.SurfaceMeasure.flatProjection
            (F.atlas.chart (F.pair x).chartIndex (x : X (m+1)))))
    (N : Set (X (m+1))) (hN : IsOpen N)
    (hΓN : frontier (D.carrier : Set (X (m+1)))⊆N) (hNF : N⊆F.room) :
    ∃ c : ActualOriginalMetricCommonCollar D gOriginal₁ gOriginal₂,
      c.normalFamily=F ∧ c.room₁=N ∧
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-c.delta) c.delta;
      let E₁ := sourceBoundarySharedNormalEndpoint (A := F.atlas) F.flow₁ F.model₁;
      let E₂ := sourceBoundarySharedNormalEndpoint (A := F.atlas) F.flow₂ F.model₂;
      ∃ (H₁ : V≃ₜ(E₁ '' V)) (H₂ : V≃ₜ(E₂ '' V)),
        (∀ q,(H₁ q : X (m+1))=E₁ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) ∧
        (∀ q,(H₂ q : X (m+1))=E₂ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) := by
  let B := F.atlas
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := B
  let g₁ := F.model₁
  let g₂ := F.model₂
  have hg₁ := F.model_smooth₁
  have hg₂ := F.model_smooth₂
  have he := F.chart_smooth
  have hs := F.inverse_chart_smooth
  let r₁ := F.radius₁
  let r₂ := F.radius₂
  let F₁ := F.flow₁
  let F₂ := F.flow₂
  have hr₁ := F.radius_pos₁
  have hr₂ := F.radius_pos₂
  have hF₁ := F.flow_law₁
  have hF₂ := F.flow_law₂
  let P := F.pair
  have hEq₁ : EqOn g₁ gOriginal₁ (closure (D.carrier : Set (X (m+1)))∩N) :=
    fun x hx => F.model_original₁ ⟨hx.1,hNF hx.2⟩
  have hEq₂ : EqOn g₂ gOriginal₂ (closure (D.carrier : Set (X (m+1)))∩N) :=
    fun x hx => F.model_original₂ ⟨hx.1,hNF hx.2⟩
  have hJets := actual_chosen_model_inward_jets_of_original_inward_jets
    D B gOriginal₁ gOriginal₂ g₁ g₂ N N hN hN hΓN hΓN hEq₁ hEq₂
    F₁ F₂ hF₁ hF₂ P hOriginalJets
  obtain ⟨δ,hδ,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,hSides,Φ,L,
    hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut₁,hOut₂,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront₁,hFront₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁,hDExt₂,hDFront₁,hDFront₂,
    B₁,B₂,C₁,C₂,hC₁,hC₂,hP₁,hP₂,
    J,hJBound,hJGraph,hJTrace,hJEnergy⟩ :=
    exists_chosen_paired_exterior_variational_geometry
      D B he hs g₁ g₂ hg₁ hg₂ r₁ r₂ F₁ F₂ hr₁ hr₂ hF₁ hF₂ P N hN hΓN
  letI : Boundary.C1ExtensionAtlas (m+1) L.source := B₁
  letI : Boundary.C1ExtensionAtlas (m+1) L.target := B₂
  let S₁ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (q,-δ/2))
  let S₂ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (q,-δ/2))
  have hNormal : ∀ x : frontier (D.carrier : Set (X (m+1))),
      ∃ O : Set (X m),IsOpen O ∧
        flatProjection ((B.chart (P x).chartIndex) (x : X (m+1)))∈O ∧
        (∀ y∈O,(y,(0 : ℝ))∈(P x).S) ∧
        ∀ k y,y∈O →
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric g₁ (ambientNormalChart (P x).e₁)
              (CalderonPatch.BoundaryLayer.signedLayerCoordinates q))
            (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
          iteratedFDerivWithin ℝ k
            (fun q => pullbackMetric g₂ (ambientNormalChart (P x).e₂)
              (CalderonPatch.BoundaryLayer.signedLayerCoordinates q))
            (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) := by
    intro x
    obtain ⟨O,hO,hxO,hOS,hJ⟩ := hJets x
    exact ⟨O,hO,hxO,hOS,
      (actual_smooth_normal_jets_lower_iff_upper _ _
        (actual_covariant_normal_metric_map_contDiff g₁ hg₁ (P x).e₁ (P x).smooth₁)
        (actual_covariant_normal_metric_map_contDiff g₂ hg₂ (P x).e₂ (P x).smooth₂)
        O).mpr hJ⟩
  obtain ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,hCoercive₂⟩ :=
    exists_actual_selected_exterior_metric_forms_of_normal_jets
      D B g₁ g₂ hg₁ hg₂ Φ hΦ hΦi F₁ F₂ hF₁ P δ hδ
      hΦS.symm.subset (fun q hq => (hPhiSame q hq).1)
      hNormal
      hPhiSide L hL hLi hLSb hLTb hClS hClT
      (fun x hx => hClEq (subset_closure hx)) hOut₁ S₁ S₂
      ⟨C₁,hC₁,hP₁⟩ ⟨C₂,hC₂,hP₂⟩
  have hΓS : frontier (D.carrier : Set (X (m+1)))⊆frontier L.source := by
    rw [hFront₁]
    exact subset_union_left
  have hΓT : frontier (D.carrier : Set (X (m+1)))⊆frontier L.target := by
    rw [hFront₂]
    exact subset_union_left
  have hFrontHat₁ : frontier L.source=
      frontier (D.carrier : Set (X (m+1)))∪frontier (Dhat₁.carrier : Set (X (m+1))) := by
    simpa only [hDFront₁] using hFront₁
  have hFrontHat₂ : frontier L.target=
      frontier (D.carrier : Set (X (m+1)))∪frontier (Dhat₂.carrier : Set (X (m+1))) := by
    simpa only [hDFront₂] using hFront₂
  obtain ⟨Jhat,hJhat⟩ := exists_actual_partial_H1_equiv_after_outer_face_eq
    L S₁ S₂ (frontier (Dhat₁.carrier : Set (X (m+1))))
      (frontier (Dhat₂.carrier : Set (X (m+1))))
      hDFront₁.symm hDFront₂.symm
      (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb J
      (hJBound (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb)
  have hBhat₁ : IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩
      (frontier (Dhat₁.carrier : Set (X (m+1)))) b₁) := by
    exact actual_exterior_form_coercive_after_outer_face_eq
      ⟨L.source,L.open_source⟩ S₁ (frontier (Dhat₁.carrier : Set (X (m+1))))
      hDFront₁.symm b₁ hCoercive₁
  have hBhat₂ : IsCoercive (exteriorMatrixForm ⟨L.target,L.open_target⟩
      (frontier (Dhat₂.carrier : Set (X (m+1)))) b₂) := by
    exact actual_exterior_form_coercive_after_outer_face_eq
      ⟨L.target,L.open_target⟩ S₂ (frontier (Dhat₂.carrier : Set (X (m+1))))
      hDFront₂.symm b₂ hCoercive₂
  refine ⟨{
    normalFamily := F
    normal_jets := hOriginalJets
    delta := δ
    delta_pos := hδ
    exterior := L
    exterior_smooth := hL
    inverse_exterior_smooth := hLi
    source_bounded := hLSb
    target_bounded := hLTb
    source_parameter := hLS
    target_parameter := hLT
    same_foot_time := ?_
    enlarged₁ := Dhat₁
    enlarged₂ := Dhat₂
    closure_inside₁ := hDCl₁
    closure_inside₂ := hDCl₂
    exterior_eq₁ := hDExt₁.symm
    exterior_eq₂ := hDExt₂.symm
    frontier_eq₁ := hFrontHat₁
    frontier_eq₂ := hFrontHat₂
    fixes_frontier := hLFix
    metric₂ := G
    metric_smooth₂ := hG
    room₁ := N
    room₂ := W
    room_open₁ := hN
    room_open₂ := hW
    room_contains₁ := ?_
    room_contains₂ := ?_
    room_regular := hNF
    target_room_subset := fun x hx => hPhiSub₂ (hWT hx)
    original_metric₁ := fun x hx => hEq₁ ⟨subset_closure hx.1,hx.2⟩
    original_metric₂ := ?_
    metric_pullback := hMetricL
    source_atlas := B₁
    target_atlas := B₂
    coefficient₁ := b₁
    coefficient₂ := b₂
    coefficient_reading₁ := hRep₁
    coefficient_reading₂ := hRep₂
    coefficient_symmetric₁ := hSym₁
    coefficient_symmetric₂ := hSym₂
    form_coercive₁ := hBhat₁
    form_coercive₂ := hBhat₂
    partial_equiv := Jhat
    partial_pullback := hJhat
    partial_trace := ?_
  },rfl,rfl,H₁,H₂,hH₁,hH₂⟩
  · intro x t ht
    have hq : (x,t)∈(univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ :=
      ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩
    have hxSource : sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (x,t)∈L.source := by
      rw [hLS]
      exact ⟨(x,t),⟨mem_univ _,ht⟩,rfl⟩
    exact (hClEq (subset_closure hxSource)).trans (hPhiSame (x,t) hq).1
  · intro x hx
    rcases hx with hx|hx
    · exact hΓN hx
    · exact hPhiSub₁ (hClS (subset_closure hx))
  · intro x hx
    apply hKW
    rcases hx with hx|hx
    · exact frontier_subset_closure (hΓT hx)
    · exact subset_closure hx
  · intro x hx
    exact (hOriginal ⟨hx.2,hx.1⟩).trans
      (hEq₂ ⟨subset_closure hx.1,hPhiSub₂ (hWT hx.2)⟩)
  · intro u
    rw [hJhat u]
    exact actual_H1_pullback_inner_fractional_trace D L hL hLi hLTb hΓS hΓT hLFix u.val

end WeightedCalderon.GreenSource
