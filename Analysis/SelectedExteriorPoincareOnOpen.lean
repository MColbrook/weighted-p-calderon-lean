module
public import ActualSourceSelectedExteriorPoincare
import Mathlib.Tactic
/-! The true selected-strip Poincare estimate on any equal actual open room, with its already selected trace atlas. Codex AI; no new analytic assumption. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_selected_open_normal_partial_poincare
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
    (hSide : ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ),
      sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) :
    let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
    let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ
    ∀ H : V≃ₜ(E '' V),
      (∀ q,(H q : X (m+1))=E (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) →
      ∀ O : TopologicalSpace.Opens (X (m+1)),
        (O : Set (X (m+1)))=E '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0) →
        ∀ BO : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))),
          letI : Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1))) := BO
          ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O
            (range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2))),
            ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) (O : Set (X (m+1))))‖ := by
  dsimp only
  intro H hH O hO BO
  rcases O with ⟨O,hOpenO⟩
  change O=sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ ''
    ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0) at hO
  subst O
  obtain ⟨_hO,C,hC,hBound⟩ :=
    actual_source_normal_partial_poincare_for_any_atlas
      D B g₁ g₂ hF₁ δ hδ P hCover hOpen hSide H hH BO
  exact ⟨C,hC,hBound⟩

end WeightedCalderon.GreenSource
