module

public import ScaledTestBootstrap

/-!
# All finite derivative orders from the actual compact-test commutator

A complete induction retains the base L2 term and loses precisely one
state derivative in every commutator. Coefficient caps are supplied at
each finite order, and the explicit resulting constants are independent
of h whenever the lower H2 constant and those caps are independent of h.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def compactTestEstimateConstant {ι : Type*} [Fintype ι]
    (n : ℕ) (C : ℝ) (K : ℕ → ι → ℝ) : ℕ → ℝ
  | 0 => C
  | k + 1 => testBootstrapStepConstant n (k + 1) C (K (k + 1)) *
      (1 + compactTestEstimateConstant n C K k * (1 + (Fintype.card (DerivIndex n k) : ℝ)))

theorem compactTestEstimateConstant_nonneg {ι : Type*} [Fintype ι]
    (C : ℝ) (hC : 0 ≤ C) (K : ℕ → ι → ℝ) (hK : ∀ k i, 0 ≤ K k i) (k : ℕ) :
    0 ≤ compactTestEstimateConstant n C K k := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    dsimp only [compactTestEstimateConstant, testBootstrapStepConstant]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
        (add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun i _ ↦ hK _ i))))
      (add_nonneg zero_le_one (mul_nonneg ih (add_nonneg zero_le_one (Nat.cast_nonneg _))))

theorem scaled_compact_test_all_orders {ι : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 ≤ h) (V : Set (EuclideanSpace ℝ (Fin n)))
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i β, (A i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i))
    (δ : ι → List (Fin n)) (hδ : ∀ i, (δ i).length ≤ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hH2 : ∀ ψ : NativeTest n, tsupport ψ.toFun ⊆ V →
      scaledNativeTestSum h 2 ψ ≤ C *
        (‖nativeTestJetLinear [] (nativeWordOperatorLinear h a ha δ ψ)‖ + ‖nativeTestJetLinear [] ψ‖))
    (K : ℕ → ι → ℝ) (hK : ∀ k i, 0 ≤ K k i)
    (hcoeff : ∀ k i β, β.length ≤ k → h ^ β.length * ‖A i β‖ ≤ K k i)
    (k : ℕ) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ V) :
    scaledNativeTestSum h (k + 2) φ ≤ compactTestEstimateConstant n C K k *
      (scaledNativeTestSum h k (nativeWordOperatorLinear h a ha δ φ) + ‖nativeTestJetLinear [] φ‖) := by
  induction k with
  | zero =>
    have hb := scaled_word_norm_le_testSum hh 0 (nativeWordOperatorLinear h a ha δ φ) [] (by simp)
    simp only [List.length_nil, pow_zero, one_mul] at hb
    exact (hH2 φ hφ).trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) hC)
  | succ k ih =>
    have hc := compactTestEstimateConstant_nonneg (n := n) C hC K hK k
    let F := scaledNativeTestSum h (k + 1) (nativeWordOperatorLinear h a ha δ φ)
    let R := ‖nativeTestJetLinear [] φ‖
    let d := (Fintype.card (DerivIndex n k) : ℝ)
    let Ck := compactTestEstimateConstant n C K k
    have hF : 0 ≤ F := scaledNativeTestSum_nonneg hh _ _
    have hR : 0 ≤ R := norm_nonneg _
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hb : 0 ≤ testBootstrapStepConstant n (k + 1) C (K (k + 1)) := by
      dsimp only [testBootstrapStepConstant]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
        (add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun i _ ↦ hK _ i)))
    have hf := scaledNativeTestSum_le_larger hh (Nat.le_succ k) (nativeWordOperatorLinear h a ha δ φ)
    have hprev : scaledNativeTestSum h (k + 2) φ ≤ Ck * (1 + d) * (F + R) := by
      calc
        _ ≤ Ck * (scaledNativeTestSum h k (nativeWordOperatorLinear h a ha δ φ) + R) := ih
        _ ≤ Ck * (d * F + R) := mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hc
        _ ≤ Ck * (1 + d) * (F + R) := by nlinarith [mul_nonneg hd hR]
    have hnext := scaled_compact_test_bootstrap_step h hh V a ha A hA δ hδ C hC hH2
      (k + 1) (K (k + 1)) (hK (k + 1)) (hcoeff (k + 1)) φ hφ
    have hsum : F + scaledNativeTestSum h (k + 2) φ ≤ (1 + Ck * (1 + d)) * (F + R) := by
      nlinarith
    have hout := hnext.trans (mul_le_mul_of_nonneg_left hsum hb)
    simpa only [compactTestEstimateConstant, F, R, d, Ck, Nat.succ_eq_add_one, add_assoc, mul_assoc] using hout

end WeightedCalderon.Friedrichs
