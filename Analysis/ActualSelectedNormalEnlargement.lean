module
public import ActualSourceNormalEnlargement
import Mathlib.Tactic
/-! A genuine smooth connected enlargement for an ALREADY SELECTED
source normal flow and width. All output uses that same endpoint,
rather than choosing a second unrelated collar. The outer face and
negative exterior are exact. Codex AI,
reusing the attributed actual source smooth-boundary, connected-fibre
and strip-closure proofs. No enlarged-domain certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_selected_source_normal_enlargement
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
    (g₁ g₂ : MetricField (m+1)) {r₁ : ℝ}
    {F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)}
    (hF₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁)
    (δ : ℝ) (hδ : 0<δ)
    (P : ∀ x : frontier (D.carrier : Set (X (m+1))),
      SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x)
    (hCover : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ),
      ∃ x,q∈(P x).N)
    (hOpen : IsOpen (sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
      ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ)))
    (U : Set (X (m+1)))
    (hEU : sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
      ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ)⊆U)
    (hSide : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ),
      sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) :
    let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ
    ∀ H : V≃ₜ(E '' V),
      (∀ q,(H q : X (m+1))=E (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) →
      ∃ Dhat : SmoothBoundedDomain (m+1),
        (Dhat.carrier : Set (X (m+1))) =
          (D.carrier : Set (X (m+1)))∪E ''
            ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) (δ/2)) ∧
        closure (D.carrier : Set (X (m+1)))⊆Dhat.carrier ∧
        (Dhat.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪U ∧
        (Dhat.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1)))=
          E '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0) ∧
        frontier (Dhat.carrier : Set (X (m+1)))=
          range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2)) ∧
        IsCompact (E '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-δ/2) (δ/2))) ∧
        E '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-δ/2) (δ/2))⊆U := by
  dsimp only
  intro H hH
  let Ω : Set (X (m+1)) := D.carrier
  let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  have hZero : range (fun q : frontier Ω => E (q,0))=frontier Ω := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      change sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (q,0)∈frontier Ω
      rw [sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q]
      exact q.property
    · intro hy
      exact ⟨⟨y,hy⟩,sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ ⟨y,hy⟩⟩
  obtain ⟨hA,hBound,hClosure,hContain,hK,hKU,hExterior,_hDisjoint⟩ :=
    normal_strip_enlargement_properties E δ hδ hOpen H hH Ω U
      D.carrier.isOpen D.bounded hZero hSide hEU
  obtain ⟨_hA₂,hSmooth⟩ := actual_source_normal_enlargement_hasSmoothBoundary
    D B g₁ g₂ hF₁ δ hδ P hCover hOpen H hH hSide
  have hConnected := normal_strip_enlargement_isConnected E δ hδ H hH Ω D.connected hSide
  let Dhat : SmoothBoundedDomain (m+1) :=
    ⟨⟨Ω∪E '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) (δ/2)),hA⟩,
      D.nonempty.mono subset_union_left,hBound,hConnected,hSmooth⟩
  refine ⟨Dhat,rfl,hClosure,hContain,hExterior,?_,hK,hKU⟩
  exact normal_strip_enlargement_frontier E δ hδ hOpen H hH Ω
    D.carrier.isOpen D.bounded hZero hSide

end WeightedCalderon.GreenSource
