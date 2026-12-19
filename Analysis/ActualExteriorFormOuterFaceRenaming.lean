module
public import ExteriorSmoothMetricCoerciveForm
public import PhysicalPartialDirichletEquivalence
/-! Actual dependent partial-H1 form transport by literal outer-face equality.
Codex AI, equality induction; the whole state space is preserved. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior
open scoped Sobolev ENNReal
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
theorem actual_exterior_form_coercive_after_outer_face_eq
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] (O : TopologicalSpace.Opens (X (m+1)))
    [Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1)))]
    (S T : Set (X (m+1))) (h : S=T)
    (A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (X (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O S A)) :
    IsCoercive (exteriorMatrixForm O T A) := by
  subst T
  exact hB
end WeightedCalderon.GreenSource
