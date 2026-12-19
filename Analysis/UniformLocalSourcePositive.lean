module

public import UniformLocalSource
public import WeakSourceNonnegative

/-! Positivity of the constructed unshifted uniformly noncritical DJ
source inverse.  This applies the proved weak maximum principle to the
literal all-H10 source equation of the actual bounded linear map;
positivity is a conclusion, not an inverse/Green hypothesis.
Author: Codex AI. The negative-probe/weak maximum
principle proofs are attributed to Codex AI and their
recorded PDEAtlas/OpenAICalderon reuse. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem uniformDJSource_nonnegative {n : ℕ}
    (hn : 0 < n) (Ω : Set (Space n)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
    (F : DerivLp n 2 Ω) (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ F x) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ wkpBaseCoordinateCLM
      (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F).val x := by
  apply nonnegative_of_uniform_DJ_source hn Ω hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F hF
  intro W
  exact (uniformDJSource_weak Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi F W).2

end WeightedCalderon.GreenSource
end
