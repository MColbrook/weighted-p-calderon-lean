module
public import ProductAmbientNormalChart
public import PhysicalCollarMetricPullback
public import SmoothSourceChartMetricTransition
import Mathlib.Tactic

/-! Actual SAME-foot/SAME-time physical collar transition yields the genuine
ambient chart germ and covariant metric pullback readout. The germ is derived
from the actual source coordinate image and the real shared-flow parameter
identity on the common strip. It is not a caller certificate.
Reuse: the reviewed source paired normal charts, actual physical transition,
explicit signed linear coordinate conversion, and attributed pullback
composition/germ calculus. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN SobolevSpace CalderonPatch.BoundaryLayer
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
  {Ω : Set (X (m+1))} [A : Boundary.C1ExtensionAtlas (m+1) Ω]
  {g₁ g₂ : MetricField (m+1)}
  {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
  {V₁ V₂ : Set (X (m+1))}

theorem source_shared_normal_ambient_transition_germ
    (H : V₁ ≃ₜ V₂) (δ : ℝ) {x : frontier Ω}
    (P : SourceNormalChartPair g₁ g₂ F₁ F₂ x)
    (hImage : sourceBoundarySharedNormalEndpoint F₁ g₁ ''
      ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) ⊆ V₁)
    (hPoint : ∀ r ∈ (univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ,
      physicalCollarTransition H (sourceBoundarySharedNormalEndpoint F₁ g₁ r) =
        sourceBoundarySharedNormalEndpoint F₂ g₂ r)
    (q : X m × ℝ) (hqS : q ∈ P.S) (hqt : q.2 ∈ Ioo (-δ) δ) :
    ambientNormalChart P.e₁ (signedLayerCoordinates q) ∈ V₁ ∧
      (physicalCollarTransition H ∘ ambientNormalChart P.e₁)
        =ᶠ[𝓝 (signedLayerCoordinates q)] ambientNormalChart P.e₂ := by
  let D : Set (X m × ℝ) := P.S ∩ {p | p.2 ∈ Ioo (-δ) δ}
  have hD : IsOpen D :=
    P.open_S.inter (isOpen_Ioo.preimage continuous_snd)
  have hqD : q ∈ D := ⟨hqS,hqt⟩
  have hMatch (p : X m × ℝ) (hp : p ∈ D) :
      P.e₁ p ∈ V₁ ∧ physicalCollarTransition H (P.e₁ p)=P.e₂ p := by
    have hpImage : p ∈ sourceFrontierFaceCoordinates P.chartIndex '' P.N := by
      rw [P.coordinate_image]
      exact hp.1
    obtain ⟨r,hrN,hrEq⟩ := hpImage
    have hTime : r.2=p.2 := congrArg Prod.snd hrEq
    have hrV : r ∈ (univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ := by
      refine ⟨mem_univ _,?_⟩
      rw [hTime]
      exact hp.2
    have hE₁ : P.e₁ p=sourceBoundarySharedNormalEndpoint F₁ g₁ r := by
      rw [← hrEq]
      exact (P.endpoint₁ r hrN).symm
    have hE₂ : P.e₂ p=sourceBoundarySharedNormalEndpoint F₂ g₂ r := by
      rw [← hrEq]
      exact (P.endpoint₂ r hrN).symm
    refine ⟨hImage ⟨r,hrV,hE₁.symm⟩,?_⟩
    rw [hE₁,hE₂]
    exact hPoint r hrV
  refine ⟨?_,?_⟩
  · rw [ambientNormalChart_apply]
    exact (hMatch q hqD).1
  · have hRoom : signedLayerCoordinates.symm (signedLayerCoordinates q) ∈ D := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hqD
    filter_upwards [(hD.preimage signedLayerCoordinates.symm.continuous).mem_nhds hRoom]
      with z hz
    change physicalCollarTransition H (P.e₁ (signedLayerCoordinates.symm z)) =
      P.e₂ (signedLayerCoordinates.symm z)
    exact (hMatch _ hz).2

theorem source_shared_normal_metric_pullback_point
    (H : V₁ ≃ₜ V₂) (hV₁ : IsOpen V₁)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) V₁)
    (δ : ℝ) {x : frontier Ω} (P : SourceNormalChartPair g₁ g₂ F₁ F₂ x)
    (hImage : sourceBoundarySharedNormalEndpoint F₁ g₁ ''
      ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) ⊆ V₁)
    (hPoint : ∀ r ∈ (univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ,
      physicalCollarTransition H (sourceBoundarySharedNormalEndpoint F₁ g₁ r) =
        sourceBoundarySharedNormalEndpoint F₂ g₂ r)
    (q : X m × ℝ) (hqS : q ∈ P.S) (hqt : q.2 ∈ Ioo (-δ) δ) :
    pullbackMetric (pullbackMetric g₂ (physicalCollarTransition H))
        (ambientNormalChart P.e₁) (signedLayerCoordinates q) =
      pullbackMetric g₂ (ambientNormalChart P.e₂) (signedLayerCoordinates q) := by
  obtain ⟨hIn,hGerm⟩ :=
    source_shared_normal_ambient_transition_germ H δ P hImage hPoint q hqS hqt
  have he := (ambientNormalChart_smooth P.e₁ P.smooth₁).differentiable
    (by simp) (signedLayerCoordinates q)
  have hPhiAt := (hPhi.contDiffAt (hV₁.mem_nhds hIn)).differentiableAt (by simp)
  exact (pullbackMetric_comp_point g₂ he hPhiAt).symm.trans
    (pullbackMetric_congr_germ g₂ hGerm)

end WeightedCalderon.GreenSource
