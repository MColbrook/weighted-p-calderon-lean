module

public import LinearizedInteriorJets

/-! The literal linearized-tensor divergence depends only on the germ
of its scalar state. The proof uses the actual coordinate conductivity
identity and twice differentiates actual eventual equalities; no
regularity or operator-congruence certificate is assumed.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.LinearizedLocal

open Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ} [NeZero n]

 theorem linearizedDivergence_congr_germ
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (f g : Space n → ℝ) (x : Space n) (heq : f =ᶠ[𝓝 x] g) :
    (∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient f z) i) x) =
    ∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient g z) i) x := by
  have h := divergenceOperator_congr_germs (coefficient p γ a) (coefficient p γ a)
    f g x (fun _ _ => Filter.EventuallyEq.rfl) heq
  change ConductivityMetric.conductivityDivergence
      (ConductivityMetric.linearizedConductivity p γ a) f x =
    ConductivityMetric.conductivityDivergence
      (ConductivityMetric.linearizedConductivity p γ a) g x at h
  simpa only [ConductivityMetric.conductivityDivergence_linearized] using h

end WeightedCalderon.LinearizedLocal
end
