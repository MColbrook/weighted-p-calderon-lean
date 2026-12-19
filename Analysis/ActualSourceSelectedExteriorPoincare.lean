module
public import SourceNormalIntervalBoundary
public import ActualNormalSliceGeometry
public import PartialDirichletPoincare
import Mathlib.Tactic
/-! Poincare for EVERY state of a SELECTED actual source normal
exterior, using ANY actual trace atlas on that same room. A larger
true negative strip and its genuine smooth atlas are constructed;
same-fibre escape and compactness give the supported estimate,
and actual partial zero extension gives the WHOLE partial-H1 bound.
No Poincare/connectedness/weak-extension certificate is supplied.
Codex AI; accepted true source geometry,
PDEAtlas Rellich/core and actual supported/partial trace proofs reused. -/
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

theorem actual_source_normal_partial_poincare_for_any_atlas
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
      let O := E '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0)
      let S := range (fun q : frontier (D.carrier : Set (X (m+1))) => E (q,-δ/2))
      ∀ BO : Boundary.C1ExtensionAtlas (m+1) O,
        letI : Boundary.C1ExtensionAtlas (m+1) O := BO
        ∃ (hO : IsOpen O) (C : ℝ),0<C ∧ ∀ u : partialDirichletH1 ⟨O,hO⟩ S,
          ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) O)‖ := by
  dsimp only
  let Ω : Set (X (m+1)) := D.carrier
  let E := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
  intro H hH BO
  letI : Boundary.C1ExtensionAtlas (m+1)
      (E '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0)) := BO
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  obtain ⟨hA,hSmoothA⟩ := actual_source_normal_interval_hasSmoothBoundary
    D B g₁ g₂ δ P hCover hOpen H hH (-7*δ/8) 0
      (by linarith) (by linarith) hδ
  have hO := normal_time_image_isOpen E δ hOpen H hH (-δ/2) 0 (by
    intro t ht
    exact ⟨by linarith [ht.1],lt_trans ht.2 hδ⟩)
  let A : TopologicalSpace.Opens (X (m+1)) :=
    ⟨E '' ((univ : Set (frontier Ω))×ˢIoo (-7*δ/8) 0),hA⟩
  let O : TopologicalSpace.Opens (X (m+1)) :=
    ⟨E '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0),hO⟩
  let S := range (fun q : frontier Ω => E (q,-δ/2))
  have hKA := normal_closed_time_image_isCompact E δ H hH (-7*δ/8) 0 (by linarith) hδ
  have hAb : Bornology.IsBounded (A : Set (X (m+1))) :=
    hKA.isBounded.subset (image_mono (by
      intro q hq
      exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩))
  have hOA : (O : Set (X (m+1)))⊆A := image_mono (by
    intro q hq
    exact ⟨mem_univ _,by linarith [hq.2.1],hq.2.2⟩)
  have hDis : Disjoint (A : Set (X (m+1))) (closure Ω) :=
    normal_negative_time_image_disjoint_closure E δ hδ hOpen H hH Ω hSide
      (-7*δ/8) (by linarith)
  have hRest (q : frontier Ω) : E (q,0)=(q : X (m+1)) :=
    sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q
  have hZero : range (fun q : frontier Ω => E (q,0))=frontier Ω := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      change E (q,0)∈frontier Ω
      rw [hRest]
      exact q.property
    · intro hx
      exact ⟨⟨x,hx⟩,hRest ⟨x,hx⟩⟩
  have hFront : frontier (O : Set (X (m+1)))=frontier Ω∪S := by
    change frontier (E '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0))=_
    rw [normal_time_interval_frontier E δ hOpen H hH
      (-δ/2) 0 (by linarith) (by linarith) hδ,hZero,union_comm]
  have hFace : frontier (O : Set (X (m+1)))∩(A : Set (X (m+1)))⊆S := by
    rintro x ⟨hx,hxA⟩
    rw [hFront] at hx
    rcases hx with hxΓ | hxS
    · exact False.elim (Set.disjoint_left.mp hDis hxA (frontier_subset_closure hxΓ))
    · exact hxS
  have hSc : IsCompact S := actual_normal_time_slice_isCompact E δ H hH (-δ/2)
    ⟨by linarith,by linarith⟩
  obtain ⟨BA,_hea,_hsa⟩ := hSmoothA.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) A.isOpen hAb
  letI : Boundary.C1ExtensionAtlas (m+1) (A : Set (X (m+1))) := BA
  obtain ⟨Cs,hCs,hSupported⟩ := supported_normal_exterior_poincare E δ hδ hOpen H hH
  obtain ⟨C,hC,hEstimate⟩ := partialDirichlet_poincare_of_supported A O hAb S
    hSc.measurableSet hFace hOA ⟨Cs,hCs,hSupported⟩
  exact ⟨hO,C,hC,hEstimate⟩

end WeightedCalderon.GreenSource
