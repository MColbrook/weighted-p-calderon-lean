module
public import SmoothPhysicalAtlas
/-! Opaque elimination of the constructed smooth atlas. Its arbitrary
propositional target prevents unrelated Holder/Sobolev instance graphs
from entering atlas construction unification. Codex AI; the genuine
SmoothPhysicalAtlas factory is reused without extra assumptions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_smooth_domain_with_constructed_atlas
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (P : Prop)
    (h : ∀ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
        (D.carrier : Set (Space (m+1))),
      (∀ i,ContDiff ℝ ∞ (A.chart i)) →
      (∀ i,ContDiff ℝ ∞ (A.chart i).symm) → P) : P := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨A,hA,hAi⟩ := exists_smooth_physical_boundary_atlas D
  exact h A hA hAi

end WeightedCalderon.GreenSource
end
