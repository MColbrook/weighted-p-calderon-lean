module

public import NativeSobolevDensity
public import NativeFullWeakEquivalence

/-!
# The actual Sobolev differential operator satisfies its true weak equation

The formal-adjoint pairing is proved first on genuine compact smooth
states, then passed by actual Sobolev density. Consequently the bounded
Sobolev operator is the literal differential operator on every actual
H^{k+2} state, rather than only an arbitrary extension from the smooth core.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
The converse full-weak/adjoint bridge is attributed to Codex AI
Codex AI in NativeFullWeakEquivalence.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.Profile

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem domainJetRow_univ (α : List (Fin n)) (φ : NativeTest n) :
    domainJetRow univ α φ = nativeTestJetLinear α φ := by
  apply Lp.ext
  rw [nativeTestJetLinear_eq]
  exact (domainJetRow_ae α φ).trans (testJetLp_ae (asGlobalTest φ) α).symm

theorem nativeSobolevOperator_formalAdjoint
    (μ : Approximation.Mollifier n) (h : ℝ) (k : ℕ)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (U : WkpSpaceOn n (k + 2) 2 univ) (ψ : NativeTest n) :
    ⟪wkpBaseCoordinateCLM U, nativeFormalAdjointRow h
      (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
      (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
      (restrictDerivLp (subset_univ univ) (J (.inl ()) [])) ψ⟫_ℝ =
        ⟪wkpBaseCoordinateCLM (nativeSobolevWordOperator h k F hF J hJ
          fullLinearDerivativeWord fullLinearDerivativeWord_length U), domainJetRow univ [] ψ⟫_ℝ := by
  let P := nativeSobolevWordOperator h k F hF J hJ fullLinearDerivativeWord fullLinearDerivativeWord_length
  let q := nativeFormalAdjointRow h (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
    (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
    (restrictDerivLp (subset_univ univ) (J (.inl ()) [])) ψ
  let r := domainJetRow univ [] ψ
  let S : Set (WkpSpaceOn n (k + 2) 2 univ) :=
    {W | ⟪wkpBaseCoordinateCLM W, q⟫_ℝ = ⟪wkpBaseCoordinateCLM (P W), r⟫_ℝ}
  have hclosed : IsClosed S := isClosed_eq
    (wkpBaseCoordinateCLM.continuous.inner continuous_const)
    ((wkpBaseCoordinateCLM.continuous.comp P.continuous).inner continuous_const)
  have hsub : Set.range (globalTestFunctionToWkpOn (n := n) (k := k + 2) (p := (2 : ENNReal)) (Ω := univ)) ⊆ S := by
    rintro W ⟨φ, rfl⟩
    have hw := native_fullWord_compact_fullWeak isOpen_univ h F hF J hJ φ
    have heq := nativeFormalAdjoint_of_fullWeak isOpen_univ h (nativeTestH1 univ φ)
      (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
      (fun i j ↦ J (.inr (.inr (i,j)))) (fun i j ↦ hJ _)
      (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
      (fun j ↦ J (.inr (.inl j))) (fun j ↦ hJ _)
      (restrictDerivLp (subset_univ univ) (J (.inl ()) []))
      (domainJetRow univ [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ)) hw ψ (subset_univ _)
    change ⟪wkpBaseCoordinateCLM _, q⟫_ℝ = ⟪wkpBaseCoordinateCLM (P _), r⟫_ℝ
    dsimp only [P, q, r]
    rw [nativeSobolevWordOperator_on_test, nativeCanonicalGraph_base, nativeCanonicalGraph_base]
    simpa only [nativeTestH1_base, domainJetRow_univ] using heq
  exact (closure_minimal hsub hclosed) (denseRange_nativeCanonicalGraph μ (k + 2) U)

theorem nativeSobolevOperator_fullWeak
    (μ : Approximation.Mollifier n) (h : ℝ) (k : ℕ)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t)) (U : WkpSpaceOn n (k + 2) 2 univ) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ univ) (J (.inr (.inr (i,j))) []))
      (nativeDivergenceDrift (Ω := univ) h (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))))
      (-restrictDerivLp (subset_univ univ) (J (.inl ()) []))
      (-wkpBaseCoordinateCLM (nativeSobolevWordOperator h k F hF J hJ
        fullLinearDerivativeWord fullLinearDerivativeWord_length U))
      (lowerOrderCLM (by omega : 1 ≤ k + 2) U) := by
  apply fullWeak_of_nativeFormalAdjoint isOpen_univ h _
    (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
    (fun i j ↦ J (.inr (.inr (i,j)))) (fun i j ↦ hJ _)
    (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
    (fun j ↦ J (.inr (.inl j))) (fun j ↦ hJ _)
  intro ψ hψ
  rw [wkpBaseCoordinateCLM_lowerOrderCLM]
  exact nativeSobolevOperator_formalAdjoint μ h k F hF J hJ U ψ

end WeightedCalderon.Friedrichs
