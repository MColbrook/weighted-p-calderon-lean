module

public import PhysicalKernelPositive
public import WeakSourceNonnegative
public import PatchedKernelMeasure

/-! Positivity of the actual uniformly noncritical physical inverse
kernel follows from the literal all-H10 source equation. The actual
weak maximum principle supplies inverse positivity; it is not an added
hypothesis. The local Dirichlet source construction supplies the source
operator itself downstream. Dimension two is retained.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹₀((Ω : Set (Space (m+1)))))
    (hsource : ∀ (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
        (W : H¹₀((Ω : Set (Space (m+1))))),
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S F).val x),
        wkpGradientCLM W.val x⟫_ℝ ∂domainMeasure Ω) =
        ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂domainMeasure Ω)
local notation "S0" => (h10SubtypeL (n := m+1) (Ω := (Ω : Set (Space (m+1))))).comp S

include hΩb hp hc hC hδ hN hγ ha hlo hhi halo hahi hsource in
 theorem uniform_physical_rectangle_nonnegative
    (R : Set (Space (m+1))) (r : PhysicalKernelRectangle Ω p γ a S0 R) :
    ∀ x ∈ r.V, ∀ y ∈ r.U, 0 ≤ r.kernel (x,y) := by
  have hpos (F : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
      (hF : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ F x) :
      ∀ᵐ x ∂domainMeasure Ω, 0 ≤ wkpBaseCoordinateCLM (S0 F) x :=
    nonnegative_of_uniform_DJ_source (Nat.succ_pos m) Ω Ω.isOpen hΩb
      p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi F hF (S F) (hsource F)
  exact physical_kernel_rectangle_nonnegative Ω p γ a S0 hpos R r

include hΩb hp hc hC hδ hN hγ ha hlo hhi halo hahi hsource in
 theorem uniform_physical_patchedKernel_nonnegative
    (R : Set (Space (m+1)))
    (cover : ∀ q ∈ regularOffDiagonal R,
      ∃ r : PhysicalKernelRectangle Ω p γ a S0 R, q.1 ∈ r.V ∧ q.2 ∈ r.U)
    (q : Space (m+1) × Space (m+1)) : 0 ≤ physicalPatchedKernel Ω p γ a S0 R cover q := by
  by_cases hq : q ∈ regularOffDiagonal R
  · let r := physicalRectangleAt Ω p γ a S0 R cover q hq
    have hs := physicalRectangleAt_spec Ω p γ a S0 R cover q hq
    rw [physicalPatchedKernel_eq_on_rectangle Ω p γ a S0 R cover r hs]
    exact uniform_physical_rectangle_nonnegative Ω hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi S hsource R r q.1 hs.1 q.2 hs.2
  · rw [physicalPatchedKernel_zero_outside Ω p γ a S0 R cover q hq]

end WeightedCalderon.GreenSource
end
