module

public import NativeSobolevOperator

/-!
# The actual finite-word Sobolev map at any sufficient input order

The operator has target order k and input order m, requiring precisely
|δ_t|+k≤m for every genuine derivative word. In particular a first-order
cutoff commutator acts from H^{k+1} to H^k. No PDE estimate is an input.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def nativeSobolevFiniteOperator {ι : Type*} [Fintype ι]
    (h : ℝ) (m k : ℕ) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (hδ : ∀ t, (δ t).length + k ≤ m) :
    WkpSpaceOn n m 2 univ →L[ℝ] WkpSpaceOn n k 2 univ :=
  ∑ t, h ^ (δ t).length •
    (nativeSobolevMultiplier k (nativeCoefficientGraph k (F t) (hF t) (J t) (hJ t))).comp
      (derivativeWordCLM (n := n) (m := m) (r := k) (p := (2 : ENNReal)) (Ω := univ)
        (δ t) (by have ht := hδ t; omega))

theorem nativeSobolevFiniteOperator_on_test {ι : Type*} [Fintype ι]
    (h : ℝ) (m k : ℕ) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (hδ : ∀ t, (δ t).length + k ≤ m) (φ : NativeTest n) :
    nativeSobolevFiniteOperator h m k F hF J hJ δ hδ
      (globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)
          (nativeWordOperatorLinear h F hF δ φ) := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [nativeCanonicalGraph_base, nativeWordOperator_base h F hF J hJ δ]
  simp only [nativeSobolevFiniteOperator, ContinuousLinearMap.sum_apply, map_sum,
    ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.comp_apply,
    nativeSobolevMultiplier_base, nativeCoefficientGraph_base, nativeDerivativeCanonical_base]

end WeightedCalderon.Friedrichs
