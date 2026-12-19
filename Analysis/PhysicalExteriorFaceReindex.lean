module
public import PhysicalPartialDirichletEquivalence
/-! Reindex the actual exterior zero face while retaining the same physical
H1 pullback. Only equality of the face sets is used. Codex AI
Codex AI, reusing genuine partial-trace spaces and physical
bounded Sobolev pullback. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
variable {m : ℕ}
theorem exists_partial_dirichlet_pullback_equiv_of_face_equalities
    (E : OpenPartialHomeomorph (ℝ^(m+1)) (ℝ^(m+1)))
    [Boundary.C1ExtensionAtlas (m+1) E.source]
    [Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (S1 S2 T1 T2 : Set (ℝ^(m+1))) (h1 : S1=T1) (h2 : S2=T2)
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ S2 ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ S1)
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM hE hEi hTarget u.val) :
    ∃ J' : partialDirichletH1 ⟨E.target,E.open_target⟩ T2 ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ T1,
      ∀ u,(J' u : H1SpaceOn (m+1) E.source)=
        boundedW1pPullbackCLM hE hEi hTarget u.val := by
  subst T1
  subst T2
  exact ⟨J,hJ⟩
end WeightedCalderon.PhysicalExterior
