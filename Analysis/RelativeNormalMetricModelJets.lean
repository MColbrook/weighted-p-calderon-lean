module
public import ActualNormalMetricJetSideIndependence
public import RelativeRegularBoundaryMetricGlobalModel
import Mathlib.Tactic
/-! One-sided ORIGINAL boundary metrics and constructed smooth models have
the SAME true inward pullback jets in every actual normal chart.
The side law derives closure membership, rather than assuming ambient values
of the original metric outside the domain. The model's opposite-side jets
are connected by the proved actual smooth within-jet equality.
Codex AI; attributed Mathlib germ/closure and source chart calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN WeightedCalderon.InterfaceGluing
open CalderonPatch.BoundaryLayer
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_normal_chart_maps_closed_inward_halfspace
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    (Ω : Set (X n)) (e : OpenPartialHomeomorph (P×ℝ) (X n))
    (hSide : ∀ q∈e.source,e q∈Ω ↔ 0<q.2) :
    MapsTo e (e.source∩upperJetHalfSpace P) (closure Ω) := by
  intro q hq
  have hqC : q∈closure ((univ : Set P)×ˢIoi (0 : ℝ)) := by
    rw [closure_prod_eq,closure_univ,closure_Ioi]
    exact hq.2
  have hqLocal := e.open_source.inter_closure ⟨hq.1,hqC⟩
  have hCont : ContinuousAt e q :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hq.1)
  have hImage := mem_closure_image hCont hqLocal
  apply closure_mono _ hImage
  rintro _ ⟨z,hz,rfl⟩
  exact (hSide z hz.1).mpr hz.2.2

theorem actual_metric_model_pullback_within_jets_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (Ω V : Set (X n)) (hV : IsOpen V) (G g : MetricField n)
    (hEq : EqOn G g (closure Ω∩V))
    (F : X n → X n) (L : E → X n) (S Q : Set E) (hQ : IsOpen Q)
    (x : E) (hxQ : x∈Q) (hxS : x∈S)
    (hFL : ContinuousAt (fun q => F (L q)) x) (hxV : F (L x)∈V)
    (hMap : MapsTo (fun q => F (L q)) (Q∩S) (closure Ω)) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun q => pullbackMetric G F (L q)) S x=
      iteratedFDerivWithin ℝ k (fun q => pullbackMetric g F (L q)) S x := by
  have hNear : ∀ᶠ q in 𝓝 x,q∈Q ∧ F (L q)∈V := by
    filter_upwards [hQ.mem_nhds hxQ,hFL (hV.mem_nhds hxV)] with q hqQ hqV
    exact ⟨hqQ,hqV⟩
  have hGerm : (fun q => pullbackMetric G F (L q))=ᶠ[𝓝[S]x]
      (fun q => pullbackMetric g F (L q)) := by
    filter_upwards [nhdsWithin_le_nhds hNear,eventually_mem_nhdsWithin] with q hq hqS
    have hm := hEq ⟨hMap ⟨hq.1,hqS⟩,hq.2⟩
    simp only [pullbackMetric,hm]
  have hValue : pullbackMetric G F (L x)=pullbackMetric g F (L x) := by
    have hm := hEq ⟨hMap ⟨hxQ,hxS⟩,hxV⟩
    simp only [pullbackMetric,hm]
  exact hGerm.iteratedFDerivWithin_eq (𝕜 := ℝ) hValue k

theorem actual_covariant_metric_model_inward_jets_eq
    {m : ℕ} (Ω V : Set (X (m+1))) (hV : IsOpen V)
    (G g : MetricField (m+1)) (hEq : EqOn G g (closure Ω∩V))
    (e : OpenPartialHomeomorph (X m×ℝ) (X (m+1))) (he : ContDiff ℝ ∞ e)
    (hSide : ∀ q∈e.source,e q∈Ω ↔ 0<q.2)
    (y : X m) (hyS : (y,(0 : ℝ))∈e.source) (hyV : e (y,0)∈V) (k : ℕ) :
    iteratedFDerivWithin ℝ k
      (fun q : X m×ℝ => pullbackMetric G (ambientNormalChart e) (signedLayerCoordinates q))
      (upperJetHalfSpace (X m)) (y,0)=
    iteratedFDerivWithin ℝ k
      (fun q : X m×ℝ => pullbackMetric g (ambientNormalChart e) (signedLayerCoordinates q))
      (upperJetHalfSpace (X m)) (y,0) := by
  apply actual_metric_model_pullback_within_jets_eq Ω V hV G g hEq
    (ambientNormalChart e) signedLayerCoordinates
    (upperJetHalfSpace (X m)) e.source e.open_source
    (y,0) hyS (show (y,(0 : ℝ))∈upperJetHalfSpace (X m) from ⟨mem_univ _,le_rfl⟩)
  · simpa only [ambientNormalChart_apply] using he.continuous.continuousAt (x := (y,0))
  · simpa only [ambientNormalChart_apply] using hyV
  · intro q hq
    simpa only [ambientNormalChart_apply] using
      actual_normal_chart_maps_closed_inward_halfspace Ω e hSide hq

theorem actual_model_opposite_jets_eq_original_inward_jets
    {m : ℕ} (Ω V : Set (X (m+1))) (hV : IsOpen V)
    (G g : MetricField (m+1)) (hG : SmoothMetric univ G)
    (hEq : EqOn G g (closure Ω∩V))
    (e : OpenPartialHomeomorph (X m×ℝ) (X (m+1))) (he : ContDiff ℝ ∞ e)
    (hSide : ∀ q∈e.source,e q∈Ω ↔ 0<q.2)
    (y : X m) (hyS : (y,(0 : ℝ))∈e.source) (hyV : e (y,0)∈V) (k : ℕ) :
    iteratedFDerivWithin ℝ k
      (fun q : X m×ℝ => pullbackMetric G (ambientNormalChart e) (signedLayerCoordinates q))
      (lowerHalfSpace (X m)) (y,0)=
    iteratedFDerivWithin ℝ k
      (fun q : X m×ℝ => pullbackMetric g (ambientNormalChart e) (signedLayerCoordinates q))
      (upperJetHalfSpace (X m)) (y,0) := by
  rw [actual_face_iterated_derivative_lower_eq_upper k _
    (actual_covariant_normal_metric_map_contDiff G hG e he) y]
  exact actual_covariant_metric_model_inward_jets_eq Ω V hV G g hEq e he hSide y hyS hyV k

theorem actual_model_normal_block_reads_original_on_inward_core
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    (Ω V : Set (X n)) (G g : MetricField n) (hEq : EqOn G g (closure Ω∩V))
    (e : OpenPartialHomeomorph (P×ℝ) (X n))
    (hSide : ∀ q∈e.source,e q∈Ω ↔ 0<q.2)
    (hNormal : ∀ q∈e.source,
      metricPair G (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
      ∀ v : P,metricPair G (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0) :
    ∀ q∈e.source∩(upperJetHalfSpace P∩e ⁻¹' V),
      metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
      ∀ v : P,metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0 := by
  intro q hq
  have hc := actual_normal_chart_maps_closed_inward_halfspace Ω e hSide ⟨hq.1,hq.2.1⟩
  have hm := hEq ⟨hc,hq.2.2⟩
  simpa only [metricPair,hm] using hNormal q hq.1

end WeightedCalderon.GreenSource
