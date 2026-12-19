module

public import SmoothSobolevOrder
public import DerivativeHolderProducts

/-!
# Tame products with positive actual endpoint budgets

For a fixed positive total derivative order, a common geometric scale
S=sum(H_i/B_i) controls every factor. Holder then produces exactly one
Sobolev budget in each summand and L-infinity budgets for the other factors.
The constant is uniform in the functions, supports and endpoint budgets.
This proves the positive-budget, positive-total-order core of (nc-9.6b).
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open PDE.Hyperbolic.NonlinearWave.Cauchy
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n q : ℕ} [NeZero n] [NeZero q]

theorem product_mul_sum_div_eq_sum_erase (B H : Fin q → ℝ)
    (hB : ∀ i, B i ≠ 0) :
    (∏ i, B i) * (∑ i, H i / B i) =
      ∑ i, H i * ∏ j ∈ Finset.univ.erase i, B j := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ B (Finset.mem_univ i)]
  field_simp [hB i]
  <;> ring

set_option maxHeartbeats 1000000 in
theorem exists_positive_budget_derivative_product_bound
    (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin q → ℝ^n → ℝ)
      (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
      (B H : Fin q → ℝ), (∀ i, 0 < B i) → (∀ i, 0 < H i) →
      (∀ i, lpNorm (u i) ∞ volume ≤ B i) →
      (∀ i, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (u i) (hu i) (hc i)‖ ≤ H i) →
      ∀ α : Fin q → List (Fin n), (∑ i, (α i).length) = k →
        MemLp (fun x => ∏ i, PDE.iteratedPartialDeriv (α i) (u i) x) 2 volume ∧
        lpNorm (fun x => ∏ i, PDE.iteratedPartialDeriv (α i) (u i) x) 2 volume ≤
          C * ∑ i, H i * ∏ j ∈ Finset.univ.erase i, B j := by
  classical
  obtain ⟨A, hA, hscale⟩ := exists_constant_scaled_derivative n k
  let C := (scalarProductHolderConstant * (2 * A)) ^ q
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hC : 0 ≤ C := pow_nonneg
    (mul_nonneg scalarProductHolderConstant_nonneg (by positivity)) _
  refine ⟨C, hC, fun u hu hc B H hB hH hbase hgraph α hsum => ?_⟩
  let S := ∑ i, H i / B i
  have hS : 0 < S := Finset.sum_pos
    (fun i _ => div_pos (hH i) (hB i)) Finset.univ_nonempty
  let r : ℝ := S ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hS _
  have hrk : r ^ k = S := Real.rpow_inv_natCast_pow hS.le hk.ne'
  have hα (i : Fin q) : (α i).length ≤ k :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (α j).length)
      (Finset.mem_univ i)).trans_eq hsum
  have htop (i : Fin q) : maxDerivativeLpNorm k k (u i) ≤ H i := by
    apply Finset.sup'_le
    intro β _
    rw [derivativeExponent_self hk]
    exact (lpNorm_iteratedPartialDeriv_le_actual_smoothGraph (hu i) (hc i)
      (List.ofFn β) (by simpa using hkm)).trans (hgraph i)
  have hratio (i : Fin q) : H i / B i ≤ S :=
    Finset.single_le_sum (fun j _ => div_nonneg (hH j).le (hB j).le)
      (Finset.mem_univ i)
  have hquot (i : Fin q) : maxDerivativeLpNorm k k (u i) / r ^ k ≤ B i := by
    rw [hrk]
    apply (div_le_iff₀ hS).mpr
    have hh := (div_le_iff₀ (hB i)).mp (hratio i)
    exact (htop i).trans (by simpa only [mul_comm] using hh)
  have hder (i : Fin q) :
      lpNorm (PDE.iteratedPartialDeriv (α i) (u i))
          (derivativeExponent k (α i).length) volume ≤
        (2 * A) * B i * r ^ (α i).length := by
    have hb := hscale (u i) ((hu i).of_le (by simp)) (hc i) r hr (α i) (hα i)
    exact (hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (hbase i) (hquot i)) hA0)
        (pow_nonneg hr.le _))).trans_eq (by ring)
  have hmem (i : Fin q) :
      MemLp (PDE.iteratedPartialDeriv (α i) (u i))
        (derivativeExponent k (α i).length) volume :=
    (PDE.contDiff_top_iteratedPartialDeriv (hu i) (α i)).continuous.memLp_of_hasCompactSupport
      ((hc i).iteratedPartialDeriv (α i))
  obtain ⟨hm, hn⟩ := actual_derivativeExponent_product_bound
    k Finset.univ (fun i => (α i).length)
      (fun i => PDE.iteratedPartialDeriv (α i) (u i)) (fun i _ => hmem i)
  rw [hsum, derivativeExponent_self hk] at hm hn
  simp only [Finset.card_univ, Fintype.card_fin] at hn
  have hp :
      (∏ i, lpNorm (PDE.iteratedPartialDeriv (α i) (u i))
        (derivativeExponent k (α i).length) volume) ≤
          ∏ i, (2 * A) * B i * r ^ (α i).length :=
    Finset.prod_le_prod₀ (fun i _ => lpNorm_nonneg) (fun i _ => hder i)
  have hprod :
      (∏ i, (2 * A) * B i * r ^ (α i).length) =
        (2 * A) ^ q * (∏ i, B i) * r ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hsum]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hm, hn.trans ?_⟩
  calc
    _ ≤ scalarProductHolderConstant ^ q *
        (∏ i, (2 * A) * B i * r ^ (α i).length) :=
      mul_le_mul_of_nonneg_left hp
        (pow_nonneg scalarProductHolderConstant_nonneg _)
    _ = C * ((∏ i, B i) * S) := by
      rw [hprod, hrk]
      dsimp [C]
      rw [mul_pow]
      ring
    _ = _ := by
      rw [product_mul_sum_div_eq_sum_erase B H (fun i => (hB i).ne')]


end

end WeightedCalderon.Nonlinear
