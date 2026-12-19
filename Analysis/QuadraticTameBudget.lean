module

public import TameSmoothDerivativeProducts

/-!
# Preserve one difference factor in the quadratic tame estimate

Exactly one input is the difference. All other inputs are components
of the bounded interpolated state. For at least two factors and a
state L-infinity bound at most one, the full tame-product budget
retains a state factor in each term. No positive lower bound on
any norm is required.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

theorem finite_prod_le_single_of_unit_bounds {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (a : ι) (ha : a ∈ s) (hunit : ∀ i ∈ s.erase a, b i ≤ 1) :
    ∏ i ∈ s, b i ≤ b a := by
  have hp : ∏ i ∈ s.erase a, b i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => hb i (Finset.mem_of_mem_erase hi)) hunit
  rw [← Finset.prod_erase_mul s b ha]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (hb a ha)

theorem tame_single_difference_budget_bound
    (q : ℕ) (hq : 2 ≤ q) (B H : Fin q → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hH : ∀ i, 0 ≤ H i)
    (a : Fin q) (Z D ZH DH : ℝ)
    (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hZH : 0 ≤ ZH) (hDH : 0 ≤ DH)
    (hZ1 : Z ≤ 1) (hBa : B a ≤ D) (hHa : H a ≤ DH)
    (hBz : ∀ i, i ≠ a → B i ≤ Z) (hHz : ∀ i, i ≠ a → H i ≤ ZH) :
    (∑ i, H i * ∏ j ∈ Finset.univ.erase i, B j) ≤
      (q : ℝ) * (Z * DH + ZH * D) := by
  classical
  have hp0 (i : Fin q) : 0 ≤ ∏ j ∈ Finset.univ.erase i, B j :=
    Finset.prod_nonneg (fun j _ => hB j)
  have hpa : ∏ j ∈ Finset.univ.erase a, B j ≤ Z := by
    have hs : (Finset.univ.erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨j,hj⟩ := hs
    have hsingle := finite_prod_le_single_of_unit_bounds (Finset.univ.erase a)
      B (fun i _ => hB i) j hj (fun i hi =>
        (hBz i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1).trans hZ1)
    exact hsingle.trans (hBz j (Finset.mem_erase.mp hj).1)
  have hpi (i : Fin q) (hi : i ≠ a) :
      ∏ j ∈ Finset.univ.erase i, B j ≤ D := by
    have ha : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
    have hsingle := finite_prod_le_single_of_unit_bounds (Finset.univ.erase i)
      B (fun j _ => hB j) a ha (fun j hj =>
        (hBz j (Finset.mem_erase.mp hj).1).trans hZ1)
    exact hsingle.trans hBa
  calc
    _ ≤ ∑ _i : Fin q, (Z * DH + ZH * D) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = a
      · subst i
        have hterm : H a * (∏ j ∈ Finset.univ.erase a, B j) ≤ DH * Z :=
          mul_le_mul hHa hpa (hp0 a) hDH
        nlinarith [mul_nonneg hZH hD]
      · have hterm : H i * (∏ j ∈ Finset.univ.erase i, B j) ≤ ZH * D :=
          mul_le_mul (hHz i hi) (hpi i hi) (hp0 i) hZH
        nlinarith [mul_nonneg hZ hDH]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem smoothTameProductBudget_single_difference_le
    {n q : ℕ} [NeZero n] [NeZero q] (hq : 2 ≤ q)
    (m : ℕ) (u : Fin q → ℝ^n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    (a : Fin q) (Z D ZH DH : ℝ)
    (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hZH : 0 ≤ ZH) (hDH : 0 ≤ DH)
    (hZ1 : Z ≤ 1) (hDa : lpNorm (u a) ∞ volume ≤ D)
    (hHa : ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
      (u a) (hu a) (hc a)‖ ≤ DH)
    (hZb : ∀ i, i ≠ a → lpNorm (u i) ∞ volume ≤ Z)
    (hHb : ∀ i, i ≠ a →
      ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) (u i) (hu i) (hc i)‖ ≤ ZH) :
    smoothTameProductBudget m u hu hc ≤ (q : ℝ) * (Z * DH + ZH * D) := by
  exact tame_single_difference_budget_bound q hq
    (fun i => lpNorm (u i) ∞ volume)
    (fun i => ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) (u i) (hu i) (hc i)‖)
    (fun _ => lpNorm_nonneg) (fun _ => norm_nonneg _)
    a Z D ZH DH hZ hD hZH hDH hZ1 hDa hHa hZb hHb


end

end WeightedCalderon.Nonlinear
