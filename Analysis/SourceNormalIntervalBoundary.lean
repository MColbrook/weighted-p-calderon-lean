module
public import CompactNormalIntervalClosure
public import SmoothNormalChartLowerBoundary
public import ActualNormalTimeIntervalGeometry
public import SourceNormalEnlargementBoundary
import Mathlib.Tactic

/-! BOTH faces of every genuine closed subinterval of the source normal collar
have actual smooth defining functions. The source normal chart covering and true
inverse height are used at the lower and upper endpoints; reflecting the normal
coordinate handles the upper endpoint. No smoothness of the interval image is
assumed. Codex AI; prior actual charts and checked
inverse-germ defining-function theorems reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_source_normal_interval_hasSmoothBoundary
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
    (g₁ g₂ : MetricField (m+1))
    {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (δ : ℝ)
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
    (a b : ℝ) (hab : a<b) (ha : -δ<a) (hb : b<δ) :
    let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let A := E '' ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo a b)
    ∃ hA : IsOpen A,HasSmoothBoundary ⟨A,hA⟩ := by
  let Ω : Set (X (m+1)) := D.carrier
  let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hAB : Ioo a b⊆Ioo (-δ) δ := by
    intro t ht
    exact ⟨lt_trans ha ht.1,lt_trans ht.2 hb⟩
  have hA := normal_time_image_isOpen E δ hOpen H hH a b hAB
  refine ⟨hA,?_⟩
  intro y hy
  change y∈frontier (E '' ((univ : Set (frontier Ω)) ×ˢ Ioo a b)) at hy
  rw [normal_time_interval_frontier E δ hOpen H hH a b hab ha hb] at hy
  rcases hy with ⟨q,rfl⟩|⟨q,rfl⟩
  · have hq : (q,a)∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) :=
      ⟨mem_univ _,ha,lt_trans hab hb⟩
    obtain ⟨x,hqx⟩ := hCover (q,a) hq
    let C := P x
    let W : Set (X (m+1)) := E '' (C.N ∩ {z | z.2∈Ioo (-δ) ((a+b)/2)})
    obtain ⟨hW,hWt,hTime⟩ := source_normal_time_image_room C (-δ) ((a+b)/2)
    have hTimeE : ∀ z∈C.N,(C.e₁.symm (E z)).2=z.2 := hTime
    have hyW : E (q,a)∈W := ⟨(q,a),⟨hqx,ha,by linarith⟩,rfl⟩
    obtain ⟨ρ,hρ,hρ0,hD,hDom⟩ := exists_defining_function_of_smooth_normal_chart
      C.e₁ C.smooth₁ C.inverse_smooth₁ W
      (E '' ((univ : Set (frontier Ω)) ×ˢ Ioo a b))
      hW hWt (E (q,a)) hyW a (hTimeE _ hqx) (by
        rintro z ⟨p,hp,rfl⟩
        rw [hTimeE p hp.1]
        have hpV : p∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) :=
          ⟨mem_univ _,hp.2.1,lt_trans hp.2.2 (by linarith)⟩
        apply (normal_time_interval_mem_iff E δ H hH a b hAB p hpV).trans
        exact ⟨fun h => h.1,fun h => ⟨h,lt_trans hp.2.2 (by linarith)⟩⟩)
    exact ⟨⟨W,hW⟩,hyW,ρ,hρ,hρ0,hD,hDom⟩
  · have hq : (q,b)∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) :=
      ⟨mem_univ _,lt_trans ha hab,hb⟩
    obtain ⟨x,hqx⟩ := hCover (q,b) hq
    let C := P x
    let W : Set (X (m+1)) := E '' (C.N ∩ {z | z.2∈Ioo ((a+b)/2) δ})
    obtain ⟨hW,hWt,hTime⟩ := source_normal_time_image_room C ((a+b)/2) δ
    have hTimeE : ∀ z∈C.N,(C.e₁.symm (E z)).2=z.2 := hTime
    have hyW : E (q,b)∈W := ⟨(q,b),⟨hqx,by linarith,hb⟩,rfl⟩
    obtain ⟨ρ,hρ,hρ0,hD,hDom⟩ := exists_defining_function_of_smooth_normal_chart_lower
      C.e₁ C.smooth₁ C.inverse_smooth₁ W
      (E '' ((univ : Set (frontier Ω)) ×ˢ Ioo a b))
      hW hWt (E (q,b)) hyW b (hTimeE _ hqx) (by
        rintro z ⟨p,hp,rfl⟩
        rw [hTimeE p hp.1]
        have hpV : p∈((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) :=
          ⟨mem_univ _,lt_trans (by linarith) hp.2.1,hp.2.2⟩
        apply (normal_time_interval_mem_iff E δ H hH a b hAB p hpV).trans
        exact ⟨fun h => h.2,fun h => ⟨lt_trans (by linarith) hp.2.1,h⟩⟩)
    exact ⟨⟨W,hW⟩,hyW,ρ,hρ,hρ0,hD,hDom⟩

end WeightedCalderon.GreenSource
