module

public import ScaledCoefficientProduct

/-!
# Uniform actual finite-word bounds in semiclassical derivative sums

The full classical Leibniz expansion bounds an order-r differential
operator from order k+r to k, with explicit derivative-count factors.
Every coefficient and state row is an actual L-infinity/L2 class.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem scaled_finite_word_test_bound {ι : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 ≤ h) (k r : ℕ)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i β, (A i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i))
    (δ : ι → List (Fin n)) (hδ : ∀ i, (δ i).length ≤ r)
    (K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hcoeff : ∀ i β, β.length ≤ k → h ^ β.length * ‖A i β‖ ≤ K i)
    (φ : NativeTest n) :
    scaledNativeTestSum h k (nativeWordOperatorLinear h a ha δ φ) ≤
      (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k * (∑ i, K i) *
        scaledNativeTestSum h (k + r) φ := by
  let M := scaledNativeTestSum h (k + r) φ
  have hM : 0 ≤ M := scaledNativeTestSum_nonneg hh _ _
  have hrow (α : List (Fin n)) (hα : α.length ≤ k) :
      h ^ α.length * ‖nativeTestJetLinear α (nativeWordOperatorLinear h a ha δ φ)‖ ≤
        (2 : ℝ) ^ k * (∑ i, K i) * M := by
    have heq : nativeTestJetLinear α (nativeWordOperatorLinear h a ha δ φ) =
        ∑ i, h ^ (δ i).length •
          testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α := by
      unfold nativeWordOperatorLinear
      rw [LinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [LinearMap.smul_apply, map_smul]
      congr 1
      rw [nativeTestJetLinear_eq]
      rfl
    have hlen : ((derivativeSplits α).length : ℝ) ≤ (2 : ℝ) ^ k := by
      rw [length_derivativeSplits]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hα
    have hterm (i : ι) : h ^ α.length * ‖h ^ (δ i).length •
        testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α‖ ≤
          (2 : ℝ) ^ k * K i * M := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh _), ← mul_assoc, ← pow_add]
      exact (scaled_coefficient_product_bound h hh (a i) (ha i) (A i) (hA i)
        (asGlobalTest φ) α (δ i) (K i) M (hK i)
        (fun β hβ ↦ hcoeff i β (hβ.trans hα)) (fun γ hγ ↦ by
          rw [← nativeTestJetLinear_eq]
          exact scaled_word_norm_le_testSum hh (k + r) φ γ (by have hi := hδ i; omega))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen (hK i)) hM)
    rw [heq]
    calc
      _ ≤ h ^ α.length * ∑ i, ‖h ^ (δ i).length •
          testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hh _)
      _ = ∑ i, h ^ α.length * ‖h ^ (δ i).length •
          testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (2 : ℝ) ^ k * K i * M := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]
  unfold scaledNativeTestSum
  calc
    (∑ d : DerivIndex n k, h ^ d.toList.length * ‖nativeTestJetLinear d.toList (nativeWordOperatorLinear h a ha δ φ)‖) ≤
        ∑ _d : DerivIndex n k, (2 : ℝ) ^ k * (∑ i, K i) * M :=
      Finset.sum_le_sum fun d _ ↦ hrow d.toList d.toList_length_le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [M, scaledNativeTestSum]
      ring

end WeightedCalderon.Friedrichs
