module
public import ActualClosedDomainScalarGradientAgreement
public import ConnectedMatchingCompletion
/-! Final ACTUAL regular-component completion for the original scalar pair.
The analytically obtained SCALAR agreement implies actual gradient agreement;
continuity and first-background noncriticality exclude a critical frontier.
The regular component and its critical-frontier property are not certificates.
Reuse: actual closed-domain scalar/gradient uniqueness, Mathlib connected
components, and the attributed TopologyContinuation/ConnectedMatchingCompletion
proofs (including pinned OpenAICalderon maximal-match topology).
Codex AI. The scalar agreement ON the component remains an explicit
analytic input here, to be discharged by the actual Green/gauge proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter
open WeightedCalderon.CriticalRegularity
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_regular_component_fills_of_C1_scalar_agreement
    {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (F1 F2 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF1 : ContDiff ℝ 1 F1) (hF2 : ContDiff ℝ 1 F2)
    (hNon1 : ∀ x∈Ω,gradient F1 x≠0)
    (seed : EuclideanSpace ℝ (Fin n)) (hSeed : seed∈Ω)
    (hNonSeed : gradient F2 seed≠0)
    (hScalar : EqOn F1 F2
      (connectedComponentIn (Ω∩{x | gradient F2 x≠0}) seed)) :
    connectedComponentIn (Ω∩{x | gradient F2 x≠0}) seed=Ω ∧
      EqOn F1 F2 Ω ∧ EqOn (gradient F1) (gradient F2) Ω ∧
      ∀ x∈Ω,gradient F2 x≠0 := by
  let S := Ω∩{x | gradient F2 x≠0}
  let C := connectedComponentIn S seed
  have hS : IsOpen S :=
    hΩ.inter (isClosed_eq (actual_gradient_continuous_of_C1 F2 hF2)
      continuous_const).isOpen_compl
  have hSeedS : seed∈S := ⟨hSeed,hNonSeed⟩
  have hC : IsOpen C := hS.connectedComponentIn
  have hScalarClosed : EqOn F1 F2 (closure C) :=
    hScalar.closure hF1.continuous hF2.continuous
  have hGradientClosed : EqOn (gradient F1) (gradient F2) (closure C) := by
    have hh := actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
      C univ hC isOpen_univ F1 F2 hF1 hF2
        (fun x hx => hScalarClosed hx.1)
    exact fun x hx => hh ⟨hx,mem_univ x⟩
  have hClosedIn : Ω∩closure C⊆C := by
    intro x hx
    have hNon2 : gradient F2 x≠0 := by
      rw [←hGradientClosed hx.2]
      exact hNon1 x hx.1
    exact WeightedCalderon.Continuation.component_closure_inter_subset
      S seed hSeedS ⟨hx.2,hx.1,hNon2⟩
  have hFill : C=Ω := connected_matching_component_fills hS inter_subset_left
    hConn hSeedS (by
      dsimp only
      intro x hx hClosure hNot
      exact False.elim (hNot (hClosedIn ⟨hx,hClosure⟩)))
  have hValues : EqOn F1 F2 Ω := hFill ▸ hScalar
  have hGradients : EqOn (gradient F1) (gradient F2) Ω := by
    intro x hx
    apply hGradientClosed
    exact subset_closure (hFill.symm ▸ hx)
  exact ⟨hFill,hValues,hGradients,fun x hx => (hGradients hx) ▸ hNon1 x hx⟩

end WeightedCalderon.GreenSource
