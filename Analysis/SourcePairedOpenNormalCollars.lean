module
public import SourcePairedNormalCharts
public import ActualSourceUniformNormalWidth
public import CompactOpenNormalStrip
import Mathlib.Tactic

/-! Source-only PAIRED open physical collars on ONE smooth atlas and ONE shared
frontier/time strip. Actual paired local chart rooms cover the true zero slice;
compactness gives one width covering EVERY strip parameter. Both physical
images are open, have the true side and prescribed collar containment, and
the actual compact closed-strip injections construct BOTH inverse
homeomorphisms. No paired collar, compatibility, inverse or open-image
certificate is a caller premise. New Codex AI;
all attributed source-atlas, geodesic, local IFT and compact topology reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_paired_open_normal_collars
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1))) ⊆ U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r₁ r₂ : ℝ)
      (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ),
      0<r₁ ∧ 0<r₂ ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g₁)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r₁ F₁ ∧
      GeodesicFlowOn (fun _ => g₂)
        (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r₂ F₂ ∧
      let E₁ := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
      let E₂ := sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ
      ∃ P : ∀ x : frontier (D.carrier : Set (X (m+1))),
          SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x,
        (∀ q∈V,∃ x,q∈(P x).N) ∧
        IsOpen (E₁ '' V) ∧ IsOpen (E₂ '' V) ∧
        frontier (D.carrier : Set (X (m+1))) ⊆ E₁ '' V ∧
        frontier (D.carrier : Set (X (m+1))) ⊆ E₂ '' V ∧
        (∀ q∈V,E₁ q∈U ∧ E₂ q∈U ∧
          (E₁ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
          (E₂ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
          ‖q.2 • sourceBoundaryMetricNormal (A := B) g₁ q.1‖<r₁ ∧
          ‖q.2 • sourceBoundaryMetricNormal (A := B) g₂ q.1‖<r₂) ∧
        ∃ (H₁ : V ≃ₜ (E₁ '' V)) (H₂ : V ≃ₜ (E₂ '' V)),
          (∀ q,(H₁ q : X (m+1))=E₁ (q : frontier (D.carrier : Set (X (m+1))) × ℝ)) ∧
          (∀ q,(H₂ q : X (m+1))=E₂ (q : frontier (D.carrier : Set (X (m+1))) × ℝ)) := by
  classical
  obtain ⟨B,he,hs⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  let Ω : Set (X (m+1)) := D.carrier
  let : Boundary.C1ExtensionAtlas (m+1) Ω := B
  obtain ⟨r₁,F₁,d₁,hr₁,hd₁,hF₁,hE₁,hI₁,hAll₁⟩ :=
    exists_source_uniform_shared_normal_width D he hs g₁ hg₁ U hU hΓU
  obtain ⟨r₂,F₂,d₂,hr₂,hd₂,hF₂,hE₂,hI₂,hAll₂⟩ :=
    exists_source_uniform_shared_normal_width D he hs g₂ hg₂ U hU hΓU
  let E₁ := sourceBoundarySharedNormalEndpoint (Ω := Ω) F₁ g₁
  let E₂ := sourceBoundarySharedNormalEndpoint (Ω := Ω) F₂ g₂
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hPairs : ∀ x : frontier Ω,Nonempty (SourceNormalChartPair g₁ g₂ F₁ F₂ x) := by
    intro x
    obtain ⟨i,hxi⟩ := exists_chart_source_of_mem_frontier x.property
    exact exists_source_paired_normal_chart i (he i) (hs i) g₁ g₂ hg₁ hg₂
      hF₁ hF₂ hr₁ hr₂ x hxi
  let P : ∀ x : frontier Ω,SourceNormalChartPair g₁ g₂ F₁ F₂ x :=
    fun x => Classical.choice (hPairs x)
  let W : Set (frontier Ω × ℝ) := ⋃ x : frontier Ω,(P x).N
  have hW : IsOpen W := isOpen_iUnion (fun x => (P x).open_N)
  have hz : (univ : Set (frontier Ω)) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    have ht0 : t=0 := ht
    subst t
    exact mem_iUnion.mpr ⟨x,(P x).mem_N⟩
  obtain ⟨d,hd,hTube⟩ := exists_closedBall_of_compact_zeroSlice
    (isCompact_univ : IsCompact (univ : Set (frontier Ω))) hW hz
  let δ : ℝ := min d₁ (min d₂ (d/2))
  have hδ : 0<δ := lt_min hd₁ (lt_min hd₂ (half_pos hd))
  have hδ₁ : δ≤d₁ := min_le_left _ _
  have hδ₂ : δ≤d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ≤d := (min_le_right _ _).trans
    ((min_le_right _ _).trans (half_le_self hd.le))
  let V : Set (frontier Ω × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hCover : ∀ q∈V,∃ x,q∈(P x).N := by
    intro q hq
    apply mem_iUnion.mp
    apply hTube
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr hq.2).le.trans hδd
  have hOpen (E : frontier Ω × ℝ → X (m+1))
      (hImages : ∀ x : frontier Ω,∀ a b : ℝ,
        IsOpen (E '' ((P x).N ∩ {q | q.2∈Ioo a b}))) : IsOpen (E '' V) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨q,hq,rfl⟩
    obtain ⟨x,hqx⟩ := hCover q hq
    refine ⟨E '' ((P x).N ∩ {p | p.2∈Ioo (-δ) δ}),?_,hImages x (-δ) δ,?_⟩
    · rintro y ⟨p,hp,rfl⟩
      exact ⟨p,⟨mem_univ _,hp.2⟩,rfl⟩
    · exact ⟨q,⟨hqx,hq.2⟩,rfl⟩
  have hClosed₁ : V ⊆ (univ : Set (frontier Ω)) ×ˢ Icc (-d₁) d₁ := by
    intro q hq
    exact ⟨mem_univ _,abs_le.mp ((abs_lt.mpr hq.2).le.trans hδ₁)⟩
  have hClosed₂ : V ⊆ (univ : Set (frontier Ω)) ×ˢ Icc (-d₂) d₂ := by
    intro q hq
    exact ⟨mem_univ _,abs_le.mp ((abs_lt.mpr hq.2).le.trans hδ₂)⟩
  have hI₁' : InjOn E₁ ((univ : Set (frontier Ω)) ×ˢ Icc (-δ) δ) := hI₁.mono (by
    intro q hq
    exact ⟨mem_univ _,abs_le.mp ((abs_le.mpr hq.2).trans hδ₁)⟩)
  have hI₂' : InjOn E₂ ((univ : Set (frontier Ω)) ×ˢ Icc (-δ) δ) := hI₂.mono (by
    intro q hq
    exact ⟨mem_univ _,abs_le.mp ((abs_le.mpr hq.2).trans hδ₂)⟩)
  obtain ⟨H₁,hH₁⟩ :=
    exists_homeomorph_open_strip_of_compact_injective_closed_strip E₁ hE₁ δ hI₁'
  obtain ⟨H₂,hH₂⟩ :=
    exists_homeomorph_open_strip_of_compact_injective_closed_strip E₂ hE₂ δ hI₂'
  refine ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,P,hCover,
    hOpen E₁ (fun x => (P x).time_image_open₁),
    hOpen E₂ (fun x => (P x).time_image_open₂),?_,?_,?_,H₁,H₂,hH₁,hH₂⟩
  · intro x hx
    let q : frontier Ω × ℝ := (⟨x,hx⟩,0)
    exact ⟨q,⟨mem_univ _,by constructor <;> linarith⟩,
      sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q.1⟩
  · intro x hx
    let q : frontier Ω × ℝ := (⟨x,hx⟩,0)
    exact ⟨q,⟨mem_univ _,by constructor <;> linarith⟩,
      sourceBoundarySharedNormalEndpoint_rest g₂ hF₂ q.1⟩
  · intro q hq
    obtain ⟨hu₁,hs₁,hv₁⟩ := hAll₁ q (hClosed₁ hq)
    obtain ⟨hu₂,hs₂,hv₂⟩ := hAll₂ q (hClosed₂ hq)
    exact ⟨hu₁,hu₂,hs₁,hs₂,hv₁,hv₂⟩

end WeightedCalderon.GreenSource
