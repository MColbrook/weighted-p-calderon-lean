module

public import HomogeneousDerivativeInterpolation
public import DerivativeHolderProducts

/-!
# The zero-total-order case of the tame product estimate

One actual factor is placed in L2, all others in L-infinity. The same
sum with exactly one Sobolev norm that appears in (nc-9.6b) bounds the
product. This includes zero inputs without any positive-norm assumption.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n q : ℕ} [NeZero n] [NeZero q]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 300000 in
theorem zero_order_tame_product_bound (m : ℕ)
    (u : Fin q → ℝ^n → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hc : ∀ i, HasCompactSupport (u i)) :
    MemLp (fun x => ∏ i, u i x) 2 volume ∧
      lpNorm (fun x => ∏ i, u i x) 2 volume ≤
        scalarProductHolderConstant ^ q *
          ∑ i, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
            (u i) (hu i) (hc i)‖ *
              ∏ j ∈ Finset.univ.erase i, lpNorm (u j) ∞ volume := by
  classical
  let a : Fin q → ℕ := fun i => if i = 0 then 1 else 0
  let B : Fin q → ℝ := fun i => lpNorm (u i) ∞ volume
  let H : Fin q → ℝ := fun i =>
    ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) (u i) (hu i) (hc i)‖
  let T : Fin q → ℝ := fun i => if i = 0 then H i else B i
  have ha : (∑ i, a i) = 1 := by simp [a]
  have hmem (i : Fin q) : MemLp (u i) (derivativeExponent 1 (a i)) volume :=
    (hu i).continuous.memLp_of_hasCompactSupport (hc i)
  have hnorm (i : Fin q) : lpNorm (u i) (derivativeExponent 1 (a i)) volume ≤ T i := by
    by_cases hi : i = 0
    · simp only [a, hi, ↓reduceIte, derivativeExponent_self (by omega : 0 < 1), T]
      exact (by simpa only [PDE.iteratedPartialDeriv] using
        lpNorm_iteratedPartialDeriv_le_actual_smoothGraph (hu 0) (hc 0) [] (by simp))
    · simp only [a, hi, ↓reduceIte, derivativeExponent_zero, T, B, le_refl]
  obtain ⟨hm, hn⟩ := actual_derivativeExponent_product_bound
    1 Finset.univ a u (fun i _ => hmem i)
  rw [ha, derivativeExponent_self (by omega : 0 < 1)] at hm hn
  simp only [Finset.card_univ, Fintype.card_fin] at hn
  have hprod :
      (∏ i, lpNorm (u i) (derivativeExponent 1 (a i)) volume) ≤ ∏ i, T i :=
    Finset.prod_le_prod₀ (fun i _ => lpNorm_nonneg) (fun i _ => hnorm i)
  have hT : (∏ i, T i) = H 0 * ∏ j ∈ Finset.univ.erase 0, B j := by
    rw [← Finset.prod_erase_mul Finset.univ T (Finset.mem_univ (0 : Fin q))]
    have hp : (∏ j ∈ Finset.univ.erase 0, T j) =
        ∏ j ∈ Finset.univ.erase 0, B j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact if_neg (Finset.ne_of_mem_erase hj)
    rw [hp]
    simp only [T, ↓reduceIte]
    ring
  have hH (i : Fin q) : 0 ≤ H i :=
    norm_nonneg (mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
      (u i) (hu i) (hc i))
  have hB (i : Fin q) : 0 ≤ B i := lpNorm_nonneg
  have hterm (i : Fin q) : 0 ≤ H i * ∏ j ∈ Finset.univ.erase i, B j :=
    mul_nonneg (hH i) (Finset.prod_nonneg (fun j _ => hB j))
  have hsum : H 0 * (∏ j ∈ Finset.univ.erase 0, B j) ≤
      ∑ i, H i * ∏ j ∈ Finset.univ.erase i, B j :=
    Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ 0)
  refine ⟨hm, hn.trans ?_⟩
  calc
    _ ≤ scalarProductHolderConstant ^ q * (∏ i, T i) :=
      mul_le_mul_of_nonneg_left hprod
        (pow_nonneg scalarProductHolderConstant_nonneg _)
    _ = scalarProductHolderConstant ^ q *
        (H 0 * ∏ j ∈ Finset.univ.erase 0, B j) := by rw [hT]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (pow_nonneg scalarProductHolderConstant_nonneg _)


end

end WeightedCalderon.Nonlinear
