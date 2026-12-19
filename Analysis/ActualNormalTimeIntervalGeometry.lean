module
public import ActualNormalStripImages
public import SourcePairedNormalCharts
import Mathlib.Tactic

/-! Actual interval membership and physical smooth inverse time rooms.
The endpoint injection recovers the SAME interval parameter. The genuine source
normal chart's coordinate-image and inverse identities give its actual physical
room and SAME inverse height. Codex AI; reviewed collar
and source chart definitions reused. No interval-boundary certificate supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem normal_time_interval_mem_iff
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (a b : ℝ) (hab : Ioo a b⊆Ioo (-δ) δ)
    (q : Q × ℝ) (hq : q∈((univ : Set Q) ×ˢ Ioo (-δ) δ)) :
    E q∈E '' ((univ : Set Q) ×ˢ Ioo a b) ↔ q.2∈Ioo a b := by
  constructor
  · rintro ⟨z,hz,hzE⟩
    have hzq := normal_time_image_injective E δ H hH
      ⟨mem_univ _,hab hz.2⟩ hq hzE
    subst z
    exact hz.2
  · intro ht
    exact ⟨q,⟨mem_univ _,ht⟩,rfl⟩

theorem source_normal_time_image_room
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
    [B : Boundary.C1ExtensionAtlas (m+1) Ω]
    {g₁ g₂ : MetricField (m+1)}
    {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    {x : frontier Ω} (C : SourceNormalChartPair g₁ g₂ F₁ F₂ x) (a b : ℝ) :
    let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let W := E '' (C.N ∩ {q | q.2∈Ioo a b})
    IsOpen W ∧ W⊆C.e₁.target ∧
      ∀ q∈C.N,(C.e₁.symm (E q)).2=q.2 := by
  have hSource (q : frontier Ω × ℝ) (hq : q∈C.N) :
      sourceFrontierFaceCoordinates C.chartIndex q∈C.e₁.source := by
    apply C.source₁
    rw [←C.coordinate_image]
    exact mem_image_of_mem _ hq
  dsimp only
  refine ⟨C.time_image_open₁ a b,?_,?_⟩
  · rintro y ⟨q,hq,rfl⟩
    rw [C.endpoint₁ q hq.1]
    exact C.e₁.map_source (hSource q hq.1)
  · intro q hq
    rw [C.endpoint₁ q hq,C.e₁.left_inv (hSource q hq)]
    rfl

end WeightedCalderon.GreenSource
