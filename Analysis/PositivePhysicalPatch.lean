module

public import PhysicalKernelPositive
public import PatchedKernelMeasure

/-! True order positivity of an actual physical source operator passes
to the globally patched separated-window kernel. The local Riesz argument
and zero extension off the regular off-diagonal have already been proved.
This auxiliary takes the literal positivity property; actual singular
and uniformly noncritical applications derive it from their PDEs.
New assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem physical_patchedKernel_nonnegative_of_source_nonnegative {m : ℕ}
    (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (hpos : ∀ F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))),
      (∀ᵐ x ∂domainMeasure Ω, 0 ≤ F x) →
        ∀ᵐ x ∂domainMeasure Ω, 0 ≤ wkpBaseCoordinateCLM (S F) x)
    (R : Set (Space (m+1)))
    (cover : ∀ q ∈ regularOffDiagonal R,
      ∃ r : PhysicalKernelRectangle Ω p γ a S R, q.1 ∈ r.V ∧ q.2 ∈ r.U)
    (q : Space (m+1) × Space (m+1)) : 0 ≤ physicalPatchedKernel (m := m) Ω p γ a S R cover q := by
  by_cases hq : q ∈ regularOffDiagonal R
  · let r := physicalRectangleAt (m := m) Ω p γ a S R cover q hq
    have hs := physicalRectangleAt_spec (m := m) Ω p γ a S R cover q hq
    rw [physicalPatchedKernel_eq_on_rectangle (m := m) Ω p γ a S R cover r hs]
    exact physical_kernel_rectangle_nonnegative (m := m) Ω p γ a S hpos R r q.1 hs.1 q.2 hs.2
  · rw [physicalPatchedKernel_zero_outside (m := m) Ω p γ a S R cover q hq]

end WeightedCalderon.GreenSource
end
