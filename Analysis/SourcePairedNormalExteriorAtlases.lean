module
public import SourceNormalIntervalBoundary
public import PairedNormalChartSymmetry
public import ActualNormalSliceGeometry
public import GeometricBoundary
import Mathlib.Tactic
/-! BOTH genuine source normal exteriors have actual smooth trace
atlases and compact separated outer faces on the SAME flow/width.
The true two-face frontier is derived from the original inverse strip.
No exterior connectedness, atlas, face separation or trace premise.
Codex AI; accepted actual paired normal
charts, compact strip geometry and real smooth atlas factory reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_source_paired_normal_exterior_atlases
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
    (g₁ g₂ : MetricField (m+1)) {r₁ r₂ : ℝ}
    {F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)}
    (hF₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (hF₂ : GeodesicFlowOn (fun _ => g₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₂ F₂)
    (δ : ℝ) (hδ : 0<δ)
    (P : ∀ x : frontier (D.carrier : Set (X (m+1))),
      SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (hCover : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ),
      ∃ x,q∈(P x).N)
    (hOpen₁ : IsOpen (sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
      ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ)))
    (hOpen₂ : IsOpen (sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ ''
      ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ))) :
    let E₁ := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let E₂ := sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂
    let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ
    ∀ (H₁ : V≃ₜ(E₁ '' V)) (H₂ : V≃ₜ(E₂ '' V)),
      (∀ q,(H₁ q : X (m+1))=E₁ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) →
      (∀ q,(H₂ q : X (m+1))=E₂ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) →
      let O₁ := E₁ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0)
      let O₂ := E₂ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0)
      let S₁ := range (fun q : frontier (D.carrier : Set (X (m+1))) => E₁ (q,-δ/2))
      let S₂ := range (fun q : frontier (D.carrier : Set (X (m+1))) => E₂ (q,-δ/2))
      ∃ (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂),
        HasSmoothBoundary ⟨O₁,hO₁⟩ ∧ HasSmoothBoundary ⟨O₂,hO₂⟩ ∧
        Bornology.IsBounded O₁ ∧ Bornology.IsBounded O₂ ∧
        IsCompact S₁ ∧ IsCompact S₂ ∧
        frontier O₁=frontier (D.carrier : Set (X (m+1)))∪S₁ ∧
        frontier O₂=frontier (D.carrier : Set (X (m+1)))∪S₂ ∧
        Disjoint S₁ (frontier (D.carrier : Set (X (m+1)))) ∧
        Disjoint S₂ (frontier (D.carrier : Set (X (m+1)))) ∧
        ∃ B₁ : Boundary.C1ExtensionAtlas (m+1) O₁,
          (∀ i : Fin B₁.N,ContDiff ℝ ∞ (fun z => B₁.chart i z)) ∧
          (∀ i : Fin B₁.N,ContDiff ℝ ∞ (fun z => (B₁.chart i).symm z)) ∧
        ∃ B₂ : Boundary.C1ExtensionAtlas (m+1) O₂,
          (∀ i : Fin B₂.N,ContDiff ℝ ∞ (fun z => B₂.chart i z)) ∧
          (∀ i : Fin B₂.N,ContDiff ℝ ∞ (fun z => (B₂.chart i).symm z)) := by
  dsimp only
  let Ω : Set (X (m+1)) := D.carrier
  let E₁ := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
  let E₂ := sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂
  intro H₁ H₂ hH₁ hH₂
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hRest₁ (q : frontier Ω) : E₁ (q,0)=(q : X (m+1)) :=
    sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q
  have hRest₂ (q : frontier Ω) : E₂ (q,0)=(q : X (m+1)) :=
    sourceBoundarySharedNormalEndpoint_rest g₂ hF₂ q
  have hZero₁ : range (fun q : frontier Ω => E₁ (q,0))=frontier Ω := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      change E₁ (q,0)∈frontier Ω
      rw [hRest₁]
      exact q.property
    · intro hx; exact ⟨⟨x,hx⟩,hRest₁ ⟨x,hx⟩⟩
  have hZero₂ : range (fun q : frontier Ω => E₂ (q,0))=frontier Ω := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      change E₂ (q,0)∈frontier Ω
      rw [hRest₂]
      exact q.property
    · intro hx; exact ⟨⟨x,hx⟩,hRest₂ ⟨x,hx⟩⟩
  obtain ⟨hO₁,hSmooth₁⟩ :=
    actual_source_normal_interval_hasSmoothBoundary D B g₁ g₂ δ P hCover
      hOpen₁ H₁ hH₁ (-δ/2) 0 (by linarith) (by linarith) hδ
  obtain ⟨hO₂,hSmooth₂⟩ :=
    actual_source_normal_interval_hasSmoothBoundary D B g₂ g₁ δ
      (fun x => (P x).symm) hCover hOpen₂ H₂ hH₂ (-δ/2) 0
      (by linarith) (by linarith) hδ
  have hK₁ := normal_closed_time_image_isCompact E₁ δ H₁ hH₁ (-δ/2) 0 (by linarith) hδ
  have hK₂ := normal_closed_time_image_isCompact E₂ δ H₂ hH₂ (-δ/2) 0 (by linarith) hδ
  have hOC : ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0)⊆univ×ˢIcc (-δ/2) 0 :=
    fun _ hx => ⟨mem_univ _,hx.2.1.le,hx.2.2.le⟩
  have hOb₁ := hK₁.isBounded.subset (image_mono hOC)
  have hOb₂ := hK₂.isBounded.subset (image_mono hOC)
  have hS₁ := actual_normal_time_slice_isCompact E₁ δ H₁ hH₁ (-δ/2) ⟨by linarith,by linarith⟩
  have hS₂ := actual_normal_time_slice_isCompact E₂ δ H₂ hH₂ (-δ/2) ⟨by linarith,by linarith⟩
  have hFront₁ := normal_time_interval_frontier E₁ δ hOpen₁ H₁ hH₁
    (-δ/2) 0 (by linarith) (by linarith) hδ
  have hFront₂ := normal_time_interval_frontier E₂ δ hOpen₂ H₂ hH₂
    (-δ/2) 0 (by linarith) (by linarith) hδ
  rw [hZero₁,union_comm] at hFront₁
  rw [hZero₂,union_comm] at hFront₂
  have hDis₁ := actual_negative_time_slice_disjoint_zero_slice E₁ δ hδ H₁ hH₁
    (-δ/2) ⟨by linarith,by linarith⟩
  have hDis₂ := actual_negative_time_slice_disjoint_zero_slice E₂ δ hδ H₂ hH₂
    (-δ/2) ⟨by linarith,by linarith⟩
  rw [hZero₁] at hDis₁
  rw [hZero₂] at hDis₂
  obtain ⟨B₁,he₁,hs₁⟩ := hSmooth₁.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) hO₁ hOb₁
  obtain ⟨B₂,he₂,hs₂⟩ := hSmooth₂.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) hO₂ hOb₂
  exact ⟨hO₁,hO₂,hSmooth₁,hSmooth₂,hOb₁,hOb₂,hS₁,hS₂,hFront₁,hFront₂,
    hDis₁,hDis₂,B₁,he₁,hs₁,B₂,he₂,hs₂⟩

end WeightedCalderon.GreenSource
