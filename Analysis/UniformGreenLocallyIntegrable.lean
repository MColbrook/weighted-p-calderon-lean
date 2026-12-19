module

public import UniformGreenProductIntegrability
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local-integrability interfaces for the actual unshifted uniformly
noncritical DJ Green candidate. Compact column L1 and joint L1 have
already been proved by the actual source inverse, positivity, pole cutoffs
and Fatou/Tonelli. Mathlib's locallyIntegrableOn_iff turns precisely
those compact-set estimates into the local distribution interfaces.
No point-source equation, pole L2 bound or inverse regularity certificate
is assumed. New assembly: Codex AI. Imported proofs retain their
Mathlib/OpenAICalderon/PDEAtlas and individual AI attribution. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1)))
    (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

local notation "G" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi

theorem uniformGreenKernel_locallyIntegrable_rows
    (q : Space (m+1)) (hq : q ∈ Ω) :
    LocallyIntegrableOn (fun y => G (q,y)) (Ω : Set (Space (m+1))) := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hKΩ hK
  exact uniformGreenKernel_integrable_on_compact Ω hΩb p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi q hq K hK hKΩ

theorem uniformGreenKernel_locallyIntegrable_columns
    (q : Space (m+1)) (hq : q ∈ Ω) :
    LocallyIntegrableOn (fun x => G (x,q)) (Ω : Set (Space (m+1))) := by
  have heq : (fun x => G (x,q)) = (fun x => G (q,x)) := by
    funext x
    exact uniformGreenKernel_symmetric Ω hΩb p c C δ N hp hc hC hδ hN
      γ a hγ ha hlo hhi halo hahi x q
  rw [heq]
  exact uniformGreenKernel_locallyIntegrable_rows Ω hΩb p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi q hq

theorem uniformGreenKernel_locallyIntegrable_joint :
    LocallyIntegrableOn G
      ((Ω : Set (Space (m+1))) ×ˢ (Ω : Set (Space (m+1)))) := by
  apply (locallyIntegrableOn_iff (Ω.isOpen.prod Ω.isOpen).isLocallyClosed).mpr
  intro K hKΩ hK
  exact uniformGreenKernel_integrableOn_isCompact Ω hΩb p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi K hK hKΩ

end WeightedCalderon.GreenSource
end
