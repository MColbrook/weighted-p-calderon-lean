module

public import ScaledOperatorCommutator
public import ScaledGraphNorm

/-!
# Genuine finite sums of semiclassical compact-test jets

These sums are exactly the actual whole-space Sobolev graph row sums.
Permutation invariance uses classical mixed partial derivatives, and every
word of admissible length is controlled by one actual canonical graph row.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def scaledNativeTestSum (h : ℝ) (k : ℕ) (φ : NativeTest n) : ℝ :=
  ∑ d : DerivIndex n k, h ^ d.toList.length * ‖nativeTestJetLinear d.toList φ‖

theorem nativeTestJetLinear_perm {α β : List (Fin n)} (hperm : α.Perm β) (φ : NativeTest n) :
    nativeTestJetLinear α φ = nativeTestJetLinear β φ := by
  rw [nativeTestJetLinear_eq, nativeTestJetLinear_eq]
  apply Lp.ext
  filter_upwards [testJetLp_ae (asGlobalTest φ) α, testJetLp_ae (asGlobalTest φ) β] with x hx hy
  rw [hx, hy]
  exact congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth φ.contDiff hperm) x

theorem scaledNativeTestSum_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (φ : NativeTest n) :
    0 ≤ scaledNativeTestSum h k φ :=
  Finset.sum_nonneg fun d _ ↦ mul_nonneg (pow_nonneg hh _) (norm_nonneg _)

theorem scaled_word_norm_le_testSum {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (φ : NativeTest n) (α : List (Fin n)) (hα : α.length ≤ k) :
    h ^ α.length * ‖nativeTestJetLinear α φ‖ ≤ scaledNativeTestSum h k φ := by
  let d := derivIndexOfList α hα
  have hp : d.toList.Perm α := derivIndexOfList_toList_perm α hα
  have heq : h ^ α.length * ‖nativeTestJetLinear α φ‖ =
      h ^ d.toList.length * ‖nativeTestJetLinear d.toList φ‖ := by
    rw [nativeTestJetLinear_perm hp, hp.length_eq]
  rw [heq]
  change h ^ d.toList.length * ‖nativeTestJetLinear d.toList φ‖ ≤
    ∑ e : DerivIndex n k, h ^ e.toList.length * ‖nativeTestJetLinear e.toList φ‖
  exact Finset.single_le_sum (fun e _ ↦ mul_nonneg (pow_nonneg hh e.toList.length) (norm_nonneg (nativeTestJetLinear e.toList φ))) (Finset.mem_univ d)

theorem scaledNativeTestSum_le_larger {h : ℝ} (hh : 0 ≤ h)
    {j k : ℕ} (hjk : j ≤ k) (φ : NativeTest n) :
    scaledNativeTestSum h j φ ≤ (Fintype.card (DerivIndex n j) : ℝ) * scaledNativeTestSum h k φ := by
  calc
    (∑ d : DerivIndex n j, h ^ d.toList.length * ‖nativeTestJetLinear d.toList φ‖) ≤
        ∑ _d : DerivIndex n j, scaledNativeTestSum h k φ :=
      Finset.sum_le_sum fun d _ ↦ scaled_word_norm_le_testSum hh k φ d.toList
        (d.toList_length_le.trans hjk)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem scaledNativeTestSum_eq_scaledGraphSum (h : ℝ) (k : ℕ) (φ : NativeTest n) :
    scaledNativeTestSum h k φ = scaledGraphSum h
      (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ) := by
  unfold scaledNativeTestSum scaledGraphSum
  apply Finset.sum_congr rfl
  intro d hd
  congr 2
  apply Lp.ext
  filter_upwards [testJetLp_ae (asGlobalTest φ) d.toList,
    globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ d] with x hx hy
  rw [nativeTestJetLinear_eq]
  exact hx.trans hy.symm

end WeightedCalderon.Friedrichs
