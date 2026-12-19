module

public import TestJetNorms
public import NativeTestRestriction

/-!
# Uniform higher-order estimate from actual compact-test H2 control

The induction differentiates a genuine finite-word differential operator.
Its commutator is the proved classical Leibniz remainder, whose state rows
have one fewer derivative. This generic step takes only the lower-order
H2 estimate; the actual elliptic H2 estimate is instantiated separately.
No higher-order estimate or inverse is an input.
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

def testBootstrapStepConstant {ι : Type*} [Fintype ι]
    (n k : ℕ) (C : ℝ) (K : ι → ℝ) : ℝ :=
  (Fintype.card (DerivIndex n (k + 2)) : ℝ) * C * (1 + (2 : ℝ) ^ k * ∑ i, K i)

theorem scaled_compact_test_bootstrap_step {ι : Type*} [Fintype ι]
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
    (k : ℕ) (K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hcoeff : ∀ i β, β.length ≤ k → h ^ β.length * ‖A i β‖ ≤ K i)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ V) :
    scaledNativeTestSum h (k + 2) φ ≤ testBootstrapStepConstant n k C K *
      (scaledNativeTestSum h k (nativeWordOperatorLinear h a ha δ φ) +
        scaledNativeTestSum h (k + 1) φ) := by
  let P := nativeWordOperatorLinear h a ha δ
  let F := scaledNativeTestSum h k (P φ)
  let M := scaledNativeTestSum h (k + 1) φ
  let Q := (2 : ℝ) ^ k * ∑ i, K i
  have hF : 0 ≤ F := scaledNativeTestSum_nonneg hh _ _
  have hM : 0 ≤ M := scaledNativeTestSum_nonneg hh _ _
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hK i)
  have hrow (γ : List (Fin n)) (hγ : γ.length ≤ k + 2) :
      h ^ γ.length * ‖nativeTestJetLinear γ φ‖ ≤ C * (1 + Q) * (F + M) := by
    let α := γ.drop 2
    let β := γ.take 2
    have hα : α.length ≤ k := by dsimp only [α]; simp only [List.length_drop]; omega
    have hβ : β.length ≤ 2 := by dsimp only [β]; exact List.length_take_le 2 γ
    have hγeq : β ++ α = γ := List.take_append_drop 2 γ
    have hcomm := scaled_operatorCommutator_bound h hh a ha A hA δ 2 hδ α φ K M hK hM
      (fun i η hη ↦ hcoeff i η (hη.trans hα)) (fun η hη ↦ by
        rw [← nativeTestJetLinear_eq]
        exact scaled_word_norm_le_testSum hh (k + 1) φ η (by omega))
    have htail : ((derivativeSplits α).tail.length : ℝ) ≤ (2 : ℝ) ^ k := by
      have hn : (derivativeSplits α).tail.length ≤ 2 ^ k :=
        (show (derivativeSplits α).tail.length ≤ (derivativeSplits α).length by
          simp only [List.length_tail]; omega).trans
          ((le_of_eq (length_derivativeSplits α)).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hα))
      exact_mod_cast hn
    have hcomm' : h ^ α.length * ‖operatorCommutatorRow h a ha δ α φ‖ ≤ Q * M :=
      hcomm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htail (Finset.sum_nonneg fun i _ ↦ hK i)) hM)
    have hP : h ^ α.length * ‖nativeTestJetLinear [] (P (derivativeTestLinear α φ))‖ ≤ F + Q * M := by
      have heq : nativeTestJetLinear [] (P (derivativeTestLinear α φ)) =
          nativeTestJetLinear α (P φ) - operatorCommutatorRow h a ha δ α φ := by
        unfold operatorCommutatorRow
        dsimp only [P]
        abel
      rw [heq]
      calc
        _ ≤ h ^ α.length * (‖nativeTestJetLinear α (P φ)‖ + ‖operatorCommutatorRow h a ha δ α φ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hh _)
        _ = h ^ α.length * ‖nativeTestJetLinear α (P φ)‖ +
            h ^ α.length * ‖operatorCommutatorRow h a ha δ α φ‖ := by ring
        _ ≤ F + Q * M := add_le_add (scaled_word_norm_le_testSum hh k (P φ) α hα) hcomm'
    have hbase : h ^ α.length * ‖nativeTestJetLinear [] (derivativeTestLinear α φ)‖ ≤ M := by
      rw [nativeTestJetLinear_derivative, List.nil_append]
      exact scaled_word_norm_le_testSum hh (k + 1) φ α (hα.trans (Nat.le_succ k))
    have htwo := (scaled_word_norm_le_testSum hh 2 (derivativeTestLinear α φ) β hβ).trans
      (hH2 (derivativeTestLinear α φ) ((derivativeTestLinear_tsupport_subset α φ).trans hφ))
    calc
      _ = h ^ α.length * (h ^ β.length * ‖nativeTestJetLinear β (derivativeTestLinear α φ)‖) := by
        rw [nativeTestJetLinear_derivative, hγeq, ← mul_assoc, ← pow_add]
        congr 2
        have hl := congrArg List.length hγeq
        simpa only [List.length_append, Nat.add_comm] using hl.symm
      _ ≤ h ^ α.length * (C *
          (‖nativeTestJetLinear [] (P (derivativeTestLinear α φ))‖ +
            ‖nativeTestJetLinear [] (derivativeTestLinear α φ)‖)) :=
        mul_le_mul_of_nonneg_left htwo (pow_nonneg hh _)
      _ = C * (h ^ α.length * ‖nativeTestJetLinear [] (P (derivativeTestLinear α φ))‖ +
          h ^ α.length * ‖nativeTestJetLinear [] (derivativeTestLinear α φ)‖) := by ring
      _ ≤ C * ((F + Q * M) + M) := mul_le_mul_of_nonneg_left (add_le_add hP hbase) hC
      _ ≤ C * (1 + Q) * (F + M) := by nlinarith [mul_nonneg hQ hF]
  unfold scaledNativeTestSum
  calc
    (∑ d : DerivIndex n (k + 2), h ^ d.toList.length * ‖nativeTestJetLinear d.toList φ‖) ≤
        ∑ _d : DerivIndex n (k + 2), C * (1 + Q) * (F + M) :=
      Finset.sum_le_sum fun d _ ↦ hrow d.toList d.toList_length_le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [testBootstrapStepConstant, Q, F, M, P, scaledNativeTestSum]
      ring

end WeightedCalderon.Friedrichs
