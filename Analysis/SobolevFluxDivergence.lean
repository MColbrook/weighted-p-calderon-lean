module

public import SobolevLinearJets

/-!
# Actual shifted divergence of the Sobolev flux

After y=hY, the operator D+(p-1)e_a is the ordinary weak derivative
in Y plus its fixed drift. Its norm bound and the inverse-normalization
multiplier bound are proved on the actual graph spaces.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

noncomputable section

variable {n k : ℕ} [NeZero n]

def shiftedSobolevDivergenceCLM (p : ℝ) (a : Fin n) :
    (Fin n → WholeHk n (k + 1)) →L[ℝ] WholeHk n k :=
  (∑ i : Fin n, (partialDerivCLM (n := n) (k := k) (p := 2) (Ω := Set.univ) i).comp (ContinuousLinearMap.proj i)) +
    (p - 1) • (lowerOrderCLM (n := n) (k := k) (m := k + 1) (p := 2) (Ω := Set.univ) (Nat.le_succ k)).comp (ContinuousLinearMap.proj a)

theorem shiftedSobolevDivergenceCLM_apply (p : ℝ) (a : Fin n)
    (V : Fin n → WholeHk n (k + 1)) :
    shiftedSobolevDivergenceCLM p a V =
      (∑ i : Fin n, partialDerivCLM i (V i)) +
        (p - 1) • lowerOrderCLM (Nat.le_succ k) (V a) := by
  simp [shiftedSobolevDivergenceCLM]

theorem norm_shiftedSobolevDivergenceCLM_apply_le (p : ℝ) (a : Fin n)
    (V : Fin n → WholeHk n (k + 1)) :
    ‖shiftedSobolevDivergenceCLM p a V‖ ≤ ((n : ℝ) + |p - 1|) * ‖V‖ := by
  rw [shiftedSobolevDivergenceCLM_apply]
  have hs : ‖∑ i : Fin n, partialDerivCLM i (V i)‖ ≤ (n : ℝ) * ‖V‖ := by
    calc
      _ ≤ ∑ i : Fin n, ‖partialDerivCLM i (V i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖V‖ := Finset.sum_le_sum (fun i _ =>
        (norm_partialDeriv_le i (V i)).trans (norm_le_pi_norm V i))
      _ = _ := by simp
  have hl : ‖lowerOrderCLM (Nat.le_succ k) (V a)‖ ≤ ‖V‖ :=
    (norm_lowerOrderCLM_apply_le (Nat.le_succ k) (V a)).trans (norm_le_pi_norm V a)
  calc
    _ ≤ ‖∑ i : Fin n, partialDerivCLM i (V i)‖ +
        ‖(p - 1) • lowerOrderCLM (Nat.le_succ k) (V a)‖ := norm_add_le _ _
    _ = ‖∑ i : Fin n, partialDerivCLM i (V i)‖ +
        |p - 1| * ‖lowerOrderCLM (Nat.le_succ k) (V a)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (n : ℝ) * ‖V‖ + |p - 1| * ‖V‖ :=
      add_le_add hs (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    _ = _ := by ring

def normalizedSobolevDivergenceCLM (p : ℝ) (a : Fin n) (b : WholeTop n k) :
    (Fin n → WholeHk n (k + 1)) →L[ℝ] WholeHk n k :=
  (wkMultiplication k b).comp (shiftedSobolevDivergenceCLM p a)

theorem normalizedSobolevDivergenceCLM_norm_sub_le
    (p : ℝ) (a : Fin n) (b : WholeTop n k) (D : ℝ) (hD : 0 ≤ D) (hb : ‖b‖ ≤ D)
    (V W : Fin n → WholeHk n (k + 1)) :
    ‖normalizedSobolevDivergenceCLM p a b V -
      normalizedSobolevDivergenceCLM p a b W‖ ≤
        (wkTopMultiplierNormBound n k * D) * ((n : ℝ) + |p - 1|) * ‖V - W‖ := by
  rw [← map_sub]
  exact (((wkMultiplication k b).le_of_opNorm_le
    (norm_wkMultiplication_coefficient_le D hD b hb) _).trans
      (mul_le_mul_of_nonneg_left
        (norm_shiftedSobolevDivergenceCLM_apply_le p a (V - W))
        (mul_nonneg (wkTopMultiplierNormBound_nonneg n k) hD))).trans_eq (by ring)


end

end WeightedCalderon.Nonlinear
