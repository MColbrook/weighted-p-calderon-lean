module
public import SourcePairedOpenNormalCollars
public import NormalStripOuterFrontier
public import NormalStripEnlargementCoordinates
public import SmoothNormalChartLevelBoundary
import Mathlib.Tactic

/-! Smooth OUTER boundary of the actual half-width normal enlargement.
Every outer-frontier point is in a real local source normal chart. Its actual
inverse normal height gives a smooth defining function, with nonzero derivative
proved from the true inverse germ. No outer-boundary smoothness is assumed.
Codex AI; prior source atlas/flow/chart proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_source_normal_enlargement_hasSmoothBoundary
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
    (g₁ g₂ : MetricField (m+1))
    {r₁ : ℝ} {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (δ : ℝ) (hδ : 0<δ)
    (P : ∀ x : frontier (D.carrier : Set (X (m+1))),
      SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (hCover : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
      Ioo (-δ) δ),∃ x,q∈(P x).N)
    (hOpen : IsOpen (sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
      ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ) ≃ₜ
      (sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
        ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : X (m+1))=sourceBoundarySharedNormalEndpoint
      (A := B) F₁ g₁ (q : frontier (D.carrier : Set (X (m+1))) × ℝ))
    (hSide : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
      Ioo (-δ) δ),(sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ q∈
        (D.carrier : Set (X (m+1))) ↔ 0<q.2)) :
    let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let A := (D.carrier : Set (X (m+1))) ∪
      E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ
        Ioo (-δ/2) (δ/2))
    ∃ hA : IsOpen A,HasSmoothBoundary ⟨A,hA⟩ := by
  let Ω : Set (X (m+1)) := D.carrier
  let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hZero : range (fun q : frontier Ω => E (q,0))=frontier Ω := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      change sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (q,0)∈frontier Ω
      rw [sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q]
      exact q.property
    · intro hy
      exact ⟨⟨y,hy⟩,sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ ⟨y,hy⟩⟩
  obtain ⟨hA,_hb,_hc,_hu,_hk,_hku,_he,_hd⟩ :=
    normal_strip_enlargement_properties E δ hδ hOpen H hH Ω univ
      D.carrier.isOpen D.bounded hZero hSide (subset_univ _)
  refine ⟨hA,?_⟩
  intro y hy
  have hf := normal_strip_enlargement_frontier E δ hδ hOpen H hH Ω
    D.carrier.isOpen D.bounded hZero hSide
  change y∈frontier (Ω∪E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) (δ/2))) at hy
  rw [hf] at hy
  obtain ⟨q,rfl⟩ := hy
  have hq : (q,-δ/2)∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) :=
    ⟨mem_univ _,by constructor <;> linarith⟩
  obtain ⟨x,hqx⟩ := hCover (q,-δ/2) hq
  let C := P x
  let W : Set (X (m+1)) := E '' (C.N ∩ {z | z.2∈Ioo (-δ) δ})
  have hW : IsOpen W := C.time_image_open₁ (-δ) δ
  have hyW : E (q,-δ/2)∈W := ⟨(q,-δ/2),⟨hqx,hq.2⟩,rfl⟩
  have hSource (z : frontier Ω × ℝ) (hz : z∈C.N) :
      sourceFrontierFaceCoordinates (A := B) C.chartIndex z∈C.e₁.source := by
    apply C.source₁
    rw [←C.coordinate_image]
    exact mem_image_of_mem _ hz
  have hTime (z : frontier Ω × ℝ) (hz : z∈C.N) :
      (C.e₁.symm (E z)).2=z.2 := by
    dsimp only [E]
    rw [C.endpoint₁ z hz,C.e₁.left_inv (hSource z hz)]
    rfl
  have hWt : W⊆C.e₁.target := by
    rintro z ⟨p,hp,rfl⟩
    dsimp only [E]
    rw [C.endpoint₁ p hp.1]
    exact C.e₁.map_source (hSource p hp.1)
  obtain ⟨ρ,hρ,hρ0,hD,hDom⟩ := exists_defining_function_of_smooth_normal_chart
    C.e₁ C.smooth₁ C.inverse_smooth₁ W
    (Ω∪E '' ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ/2) (δ/2)))
    hW hWt (E (q,-δ/2)) hyW (-δ/2) (hTime _ hqx) (by
      rintro z ⟨p,hp,rfl⟩
      rw [hTime p hp.1]
      exact normal_strip_enlargement_mem_iff E δ hδ H hH Ω hSide p
        ⟨mem_univ _,hp.2⟩)
  exact ⟨⟨W,hW⟩,hyW,ρ,hρ,hρ0,hD,hDom⟩

end WeightedCalderon.GreenSource
