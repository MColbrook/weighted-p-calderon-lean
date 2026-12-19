module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PositiveDerivativeProducts
public import ZeroOrderTameProducts
public import HomogeneousSmoothInterpolation

/-!
# The complete smooth tame-product bound in the manuscript appendix

This is equation (nc-9.6b) for every finite family of smooth compact scalar
functions and nonnegative derivative orders whose sum is at most m.
The single constant depends on n,m and the number of factors, never on the
functions or their supports. Zero inputs and zero total derivative order
are included. Extension to nonsmooth Sobolev inputs is separate work.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n q : ℕ} [NeZero n] [NeZero q]

def smoothTameProductBudget (m : ℕ) (u : Fin q → ℝ^n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i)) : ℝ :=
  ∑ i, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
      (u i) (hu i) (hc i)‖ *
    ∏ j ∈ Finset.univ.erase i, lpNorm (u j) ∞ volume

theorem smoothTameProductBudget_nonneg (m : ℕ) (u : Fin q → ℝ^n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i)) :
    0 ≤ smoothTameProductBudget m u hu hc := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun j _ => lpNorm_nonneg))

set_option maxHeartbeats 1000000 in
theorem exists_tame_smooth_derivative_product_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin q → ℝ^n → ℝ)
      (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
      (α : Fin q → List (Fin n)), (∑ i, (α i).length) ≤ m →
        MemLp (fun x => ∏ i, PDE.iteratedPartialDeriv (α i) (u i) x) 2 volume ∧
        lpNorm (fun x => ∏ i, PDE.iteratedPartialDeriv (α i) (u i) x) 2 volume ≤
          C * smoothTameProductBudget m u hu hc := by
  classical
  have hpos (i : Fin m) :=
    exists_positive_budget_derivative_product_bound
      (n := n) (q := q) (i.val + 1) m (by omega) (by omega)
  choose P hP hbound using hpos
  let C0 := scalarProductHolderConstant ^ q
  let C := C0 + ∑ i, P i
  have hC0 : 0 ≤ C0 := pow_nonneg scalarProductHolderConstant_nonneg _
  have hPs : 0 ≤ ∑ i, P i := Finset.sum_nonneg (fun i _ => hP i)
  have hC : 0 ≤ C := add_nonneg hC0 hPs
  have hC0C : C0 ≤ C := le_add_of_nonneg_right hPs
  have hPC (i : Fin m) : P i ≤ C :=
    (Finset.single_le_sum (fun j _ => hP j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hC0)
  refine ⟨C, hC, fun u hu hc α htotal => ?_⟩
  have hbudget := smoothTameProductBudget_nonneg m u hu hc
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hz
    have hprod : (fun x => ∏ j, PDE.iteratedPartialDeriv (α j) (u j) x) = 0 := by
      funext x
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hi]
        exact PDE.iteratedPartialDeriv_zero (α i) x)
    rw [hprod]
    exact ⟨MemLp.zero, by simpa only [lpNorm_zero] using mul_nonneg hC hbudget⟩
  have hne (i : Fin q) : u i ≠ 0 := fun hi => hz ⟨i, hi⟩
  let B : Fin q → ℝ := fun i => lpNorm (u i) ∞ volume
  let H : Fin q → ℝ := fun i =>
    ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) (u i) (hu i) (hc i)‖
  have hB (i : Fin q) : 0 < B i :=
    lpNorm_pos_of_continuous_nonzero (u i) (hu i).continuous
      ((hu i).continuous.memLp_of_hasCompactSupport (hc i)) (by simp) (hne i)
  have hH (i : Fin q) : 0 < H i :=
    (lpNorm_pos_of_continuous_nonzero (u i) (hu i).continuous
      ((hu i).continuous.memLp_of_hasCompactSupport (hc i))
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hne i)).trans_le
      (by simpa only [PDE.iteratedPartialDeriv] using
        lpNorm_iteratedPartialDeriv_le_actual_smoothGraph (k := m) (hu i) (hc i) [] (by simp))
  by_cases hk : (∑ i, (α i).length) = 0
  · have hwords (i : Fin q) : α i = [] := by
      apply List.length_eq_zero_iff.mp
      have hh := Finset.single_le_sum
        (fun j _ => Nat.zero_le (α j).length) (Finset.mem_univ i)
      rw [hk] at hh
      omega
    have hfun : (fun x => ∏ i, PDE.iteratedPartialDeriv (α i) (u i) x) =
        (fun x => ∏ i, u i x) := by
      funext x
      apply Finset.prod_congr rfl
      intro i _
      rw [hwords i]
      rfl
    obtain ⟨hm, hn⟩ := zero_order_tame_product_bound m u hu hc
    change lpNorm (fun x => ∏ i, u i x) 2 volume ≤ C0 * smoothTameProductBudget m u hu hc at hn
    rw [hfun]
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right hC0C hbudget)⟩
  · let i : Fin m := ⟨(∑ j, (α j).length) - 1, by omega⟩
    have hi : i.val + 1 = ∑ j, (α j).length := by dsimp [i]; omega
    obtain ⟨hm, hn⟩ := hbound i u hu hc B H hB hH (fun _ => le_rfl) (fun _ => le_rfl)
      α hi.symm
    change lpNorm (fun x => ∏ j, PDE.iteratedPartialDeriv (α j) (u j) x) 2 volume ≤
      P i * smoothTameProductBudget m u hu hc at hn
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right (hPC i) hbudget)⟩


end

end WeightedCalderon.Nonlinear
