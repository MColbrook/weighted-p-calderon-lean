module

public import NativeSobolevEquation
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness

/-!
# Actual L2 forcing is determined by the compact-test equation

Zeroth-order weak derivative uniqueness identifies two actual L2 classes
from their true compact-test pairings. Consequently two actual H1 states
with the same base and the same native operator have the same forcing.
This identifies a reconstructed local Sobolev operator with the original
L2 data, rather than adding that identification as a field.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem nativeL2_ext_of_pairings (hΩ : IsOpen Ω) (f g : DerivLp n 2 Ω)
    (heq : ∀ φ : NativeTest n, tsupport φ.toFun ⊆ Ω →
      ⟪f, domainJetRow Ω [] φ⟫_ℝ = ⟪g, domainJetRow Ω [] φ⟫_ℝ) : f = g := by
  have hff : HasWeakDerivativeOn (n := n) Ω [] (f : EuclideanSpace ℝ (Fin n) → ℝ) f :=
    hasWeakDerivativeOn_nil (memLp_locallyIntegrableOn_domain (Lp.memLp f) (by norm_num : (1 : ENNReal) ≤ 2))
  have hfg : HasWeakDerivativeOn (n := n) Ω [] (f : EuclideanSpace ℝ (Fin n) → ℝ) g := by
    refine ⟨hff.locallyIntegrable_f,
      memLp_locallyIntegrableOn_domain (Lp.memLp g) (by norm_num : (1 : ENNReal) ≤ 2), ?_⟩
    intro φ hφ
    have hv := heq φ hφ
    rw [inner_domainJetRow_eq_integral, inner_domainJetRow_eq_integral] at hv
    simpa only [PDE.iteratedPartialDeriv, List.length_nil, pow_zero, one_mul] using hv
  exact Lp.ext (hff.unique_ae hΩ hfg)

theorem native_forcing_unique_of_base_ae
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f g : DerivLp n 2 Ω) (u v : H¹(Ω))
    (hu : IsInteriorWeakFullDivergenceSolution a b c f u)
    (hv : IsInteriorWeakFullDivergenceSolution a b c g v)
    (hbase : baseRepresentative u =ᵐ[domainMeasure n Ω] baseRepresentative v) : f = g := by
  have huv : u = v := wkpBaseCoordinateCLM_injective hΩ (Lp.ext hbase)
  have hload : loadFunctional f = loadFunctional g := by
    rw [← hu.2, ← hv.2, huv]
  apply nativeL2_ext_of_pairings hΩ f g
  intro φ hφ
  let ψ : TestFunctionOn n Ω := ⟨φ, hφ⟩
  have htest := congrArg (fun L : StrongDual ℝ (H¹₀(Ω)) ↦ L (testFunctionToH10 ψ)) hload
  change ⟪f, baseCoordCLM (testFunctionToH10 ψ)⟫_ℝ =
    ⟪g, baseCoordCLM (testFunctionToH10 ψ)⟫_ℝ at htest
  rw [← domainJetRow_domain_test_base ψ] at htest
  exact htest

end WeightedCalderon.Friedrichs
