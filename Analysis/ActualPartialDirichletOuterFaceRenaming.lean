module
public import PhysicalPartialDirichletEquivalence
/-! Literal outer-face equality transports the SAME whole partial-H1
equivalence and its actual pullback graph; no source space is restricted.
Codex AI, equality induction only. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior SobolevSpace.WeakChangeOfVariables
open scoped ContDiff Sobolev
set_option autoImplicit false

theorem exists_actual_partial_H1_equiv_after_outer_face_eq
    {m : ℕ} (L : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) L.source]
    [Boundary.C1ExtensionAtlas (m+1) L.target]
    (S₁ S₂ T₁ T₂ : Set (X (m+1))) (h₁ : S₁=T₁) (h₂ : S₂=T₂)
    (hL : ContDiff ℝ 1 L) (hLi : ContDiff ℝ 1 L.symm)
    (hTarget : Bornology.IsBounded L.target)
    (J : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂ ≃L[ℝ]
      partialDirichletH1 ⟨L.source,L.open_source⟩ S₁)
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) L.source)=
      boundedW1pPullbackCLM hL hLi hTarget u.val) :
    ∃ Jhat : partialDirichletH1 ⟨L.target,L.open_target⟩ T₂ ≃L[ℝ]
        partialDirichletH1 ⟨L.source,L.open_source⟩ T₁,
      ∀ u,(Jhat u : H1SpaceOn (m+1) L.source)=
        boundedW1pPullbackCLM hL hLi hTarget u.val := by
  subst T₁
  subst T₂
  exact ⟨J,hJ⟩

end WeightedCalderon.GreenSource
