module

public import NativeTestRestriction
public import InteriorWeakDensity

/-!
# Actual formal-adjoint test rows for a nondivergence operator

This module integrates by parts against an actual H1 graph. The unknown
need not be smooth. All test derivatives and all coefficient jets are
genuine classical derivatives represented by actual L2/L-infinity classes.
The resulting drift is h² div(A) − h b for the weak operator −P_h.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem domainJetRow_derivative (α δ : List (Fin n)) (φ : NativeTest n) :
    domainJetRow Ω α (derivativeTestLinear δ φ) = domainJetRow Ω (α ++ δ) φ := by
  unfold domainJetRow
  rw [nativeTestJetLinear_derivative]

theorem native_H1_coefficient_second_IBP (hΩ : MeasurableSet Ω)
    (u : H¹(Ω)) (i j : Fin n)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) :
    ⟪wkpBaseCoordinateCLM u, domainJetRow Ω [j, i] (coefficientMultiplierLinear a ha φ)⟫_ℝ =
      -⟪restrictDerivLp (subset_univ Ω) (A []) • wkpCoordinateCLM (singleDerivIndex n j) u,
        domainJetRow Ω [i] φ⟫_ℝ -
      ⟪restrictDerivLp (subset_univ Ω) (A [i]) • wkpCoordinateCLM (singleDerivIndex n j) u,
        domainJetRow Ω [] φ⟫_ℝ := by
  have hs : tsupport (derivativeTestLinear [i] (coefficientMultiplierLinear a ha φ)).toFun ⊆ Ω :=
    (derivativeTestLinear_tsupport_subset [i] _).trans
      ((coefficientMultiplierLinear_tsupport_subset a ha φ).trans hφ)
  have heq := native_H1_test_IBP u j (derivativeTestLinear [i] (coefficientMultiplierLinear a ha φ)) hs
  simp only [domainJetRow_derivative, List.singleton_append, List.nil_append] at heq
  rw [domainJetRow_coefficient_first hΩ a ha A hA, inner_add_right,
    ← inner_lpSMul_left_eq_right, ← inner_lpSMul_left_eq_right] at heq
  linarith

theorem native_H1_coefficient_first_IBP (hΩ : MeasurableSet Ω)
    (u : H¹(Ω)) (i : Fin n)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (B : List (Fin n) → DerivLp n ∞ univ)
    (hB : ∀ β, (B β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β b)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) :
    ⟪wkpBaseCoordinateCLM u, domainJetRow Ω [i] (coefficientMultiplierLinear b hb φ)⟫_ℝ =
      -⟪restrictDerivLp (subset_univ Ω) (B []) • wkpCoordinateCLM (singleDerivIndex n i) u,
        domainJetRow Ω [] φ⟫_ℝ := by
  have heq := native_H1_test_IBP u i (coefficientMultiplierLinear b hb φ)
    ((coefficientMultiplierLinear_tsupport_subset b hb φ).trans hφ)
  rw [domainJetRow_coefficient_base hΩ b hb B hB, ← inner_lpSMul_left_eq_right] at heq
  exact heq

def nativeFormalAdjointRow (h : ℝ)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (c : DerivLp n ∞ Ω) (φ : NativeTest n) : DerivLp n 2 Ω :=
  h ^ 2 • (∑ i, ∑ j, domainJetRow Ω [j, i] (coefficientMultiplierLinear (a i j) (ha i j) φ)) -
    h • (∑ i, domainJetRow Ω [i] (coefficientMultiplierLinear (b i) (hb i) φ)) +
      c • domainJetRow Ω [] φ

theorem inner_nativeFormalAdjointRow (hΩ : MeasurableSet Ω)
    (h : ℝ) (u : H¹(Ω))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i j β, (A i j β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hB : ∀ i β, (B i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (b i))
    (c : DerivLp n ∞ Ω) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) :
    ⟪wkpBaseCoordinateCLM u, nativeFormalAdjointRow h a ha b hb c φ⟫_ℝ =
      -(h ^ 2) * (∑ i, ∑ j,
        ⟪restrictDerivLp (subset_univ Ω) (A i j []) • wkpCoordinateCLM (singleDerivIndex n j) u,
          domainJetRow Ω [i] φ⟫_ℝ) -
      h ^ 2 * (∑ i, ∑ j,
        ⟪restrictDerivLp (subset_univ Ω) (A i j [i]) • wkpCoordinateCLM (singleDerivIndex n j) u,
          domainJetRow Ω [] φ⟫_ℝ) +
      h * (∑ i,
        ⟪restrictDerivLp (subset_univ Ω) (B i []) • wkpCoordinateCLM (singleDerivIndex n i) u,
          domainJetRow Ω [] φ⟫_ℝ) +
      ⟪c • wkpBaseCoordinateCLM u, domainJetRow Ω [] φ⟫_ℝ := by
  have hs (i j : Fin n) := native_H1_coefficient_second_IBP hΩ u i j (a i j) (ha i j) (A i j) (hA i j) φ hφ
  have hf (i : Fin n) := native_H1_coefficient_first_IBP hΩ u i (b i) (hb i) (B i) (hB i) φ hφ
  simp only [nativeFormalAdjointRow, inner_add_right, inner_sub_right, real_inner_smul_right,
    inner_sum, hs, hf, ← inner_lpSMul_left_eq_right,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end WeightedCalderon.Friedrichs
