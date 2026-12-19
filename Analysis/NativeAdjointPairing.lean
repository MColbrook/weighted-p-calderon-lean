module

public import NativeAdjointExpansion

/-!
# Actual L2 pairing of the full nondivergence formal adjoint

The unknown has only L2 membership. Classical coefficient/test Leibniz
rules derive the lower coefficients of the full divergence adjoint:
first coefficient h² div(A)−hb and zero coefficient h² div div(A)−h div(b)+c.
No weak derivative or derivative bound of the unknown is an input.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem inner_nativeAdjointFirst (h : ℝ)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (w : L2Row n) (φ : NativeTest n) :
    (∑ j, ⟪nativeAdjointFirst h J j • w, nativeTestJetLinear [j] φ⟫_ℝ) =
      h ^ 2 * (∑ i, ∑ j, ⟪J (.inr (.inr (i,j))) [i] • w, nativeTestJetLinear [j] φ⟫_ℝ) -
      h * (∑ j, ⟪J (.inr (.inl j)) [] • w, nativeTestJetLinear [j] φ⟫_ℝ) := by
  have heq (j : Fin n) :
      ⟪nativeAdjointFirst h J j • w, nativeTestJetLinear [j] φ⟫_ℝ =
        h ^ 2 * (∑ i, ⟪J (.inr (.inr (i,j))) [i] • w, nativeTestJetLinear [j] φ⟫_ℝ) -
          h * ⟪J (.inr (.inl j)) [] • w, nativeTestJetLinear [j] φ⟫_ℝ := by
    change coefficientPairingLinear w (nativeTestJetLinear [j] φ)
      (h ^ 2 • (∑ i, J (.inr (.inr (i,j))) [i]) - h • J (.inr (.inl j)) []) = _
    rw [map_sub, map_smul, map_smul, map_sum]
    rfl
  simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

theorem inner_nativeAdjointZero (h : ℝ)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (w : L2Row n) (φ : NativeTest n) :
    ⟪nativeAdjointZero h J • w, nativeTestJetLinear [] φ⟫_ℝ =
      h ^ 2 * (∑ i, ∑ j, ⟪J (.inr (.inr (i,j))) [j,i] • w, nativeTestJetLinear [] φ⟫_ℝ) -
      h * (∑ j, ⟪J (.inr (.inl j)) [j] • w, nativeTestJetLinear [] φ⟫_ℝ) +
      ⟪J (.inl ()) [] • w, nativeTestJetLinear [] φ⟫_ℝ := by
  change coefficientPairingLinear w (nativeTestJetLinear [] φ)
    (h ^ 2 • (∑ i, ∑ j, J (.inr (.inr (i,j))) [j,i]) - h • (∑ j, J (.inr (.inl j)) [j]) + J (.inl ()) []) = _
  rw [map_add, map_sub, map_smul, map_smul, map_sum, map_sum]
  simp only [map_sum]
  rfl

theorem inner_nativeFormalAdjointRow_L2
    (h : ℝ) (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t)) (w : L2Row n) (φ : NativeTest n) :
    ⟪w, nativeFormalAdjointRow (Ω := univ) h
      (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
      (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _) (J (.inl ()) []) φ⟫_ℝ =
      h ^ 2 * (∑ i, ∑ j,
        (⟪J (.inr (.inr (i,j))) [] • w, nativeTestJetLinear [j,i] φ⟫_ℝ +
          ⟪J (.inr (.inr (i,j))) [j] • w, nativeTestJetLinear [i] φ⟫_ℝ)) +
      (∑ j, ⟪nativeAdjointFirst h J j • w, nativeTestJetLinear [j] φ⟫_ℝ) +
      ⟪nativeAdjointZero h J • w, nativeTestJetLinear [] φ⟫_ℝ := by
  rw [inner_nativeAdjointFirst, inner_nativeAdjointZero]
  have hs (i j : Fin n) := domainJetRow_coefficient_second (Ω := univ) MeasurableSet.univ
    (F (.inr (.inr (i,j)))) (hF _) (J (.inr (.inr (i,j)))) (hJ _) φ j i
  have hf (j : Fin n) := domainJetRow_coefficient_first (Ω := univ) MeasurableSet.univ
    (F (.inr (.inl j))) (hF _) (J (.inr (.inl j))) (hJ _) φ j
  simp only [nativeFormalAdjointRow, inner_add_right, inner_sub_right, real_inner_smul_right,
    inner_sum, hs, hf, domainJetRow_univ, restrictDerivLp_univ_eq, inner_add_right,
    ← inner_lpSMul_left_eq_right, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end WeightedCalderon.Friedrichs
