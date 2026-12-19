module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Tactic

/-!
# A proved real Moser recurrence bound

A genuine superlinear energy recurrence with geometric coefficient growth
has uniformly bounded normalized roots. The outside constant is chosen
before the energy sequence. Mathlib's geometric/arithmetic-geometric
summability theorems control the full infinite product; no numerical oracle
or supplied iteration conclusion is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_uniform_moser_root_bound (C B χ : ℝ)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hχ : 1 < χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℕ → ℝ,
      (∀ j, 1 ≤ Y j) →
      (∀ j, Y (j + 1) ≤ (C * B ^ j * Y j) ^ χ) →
      ∀ j, (Y j) ^ ((χ ^ j)⁻¹) ≤ D * Y 0 := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  let a : ℕ → ℝ := fun j => (Real.log C + (j : ℝ) * Real.log B) / χ ^ j
  have hq : ‖χ⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hχ0)]
    exact inv_lt_one_of_one_lt₀ hχ
  have hs : Summable a := by
    have h0 := (summable_geometric_of_norm_lt_one hq).mul_left (Real.log C)
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.mul_left (Real.log B)
    apply (h0.add h1).congr
    intro j
    dsimp [a]
    rw [div_eq_mul_inv, inv_pow]
    ring
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  let A := ∑' j, a j
  refine ⟨Real.exp A, Real.exp_pos _, ?_⟩
  intro Y hY hstep
  have hY0 (j : ℕ) : 0 < Y j := zero_lt_one.trans_le (hY j)
  have hlogstep (j : ℕ) : Real.log (Y (j + 1)) / χ ^ (j + 1) ≤
      Real.log (Y j) / χ ^ j + a j := by
    have hpos : 0 < C * B ^ j * Y j := mul_pos (mul_pos hC0 (pow_pos hB0 j)) (hY0 j)
    have hh := Real.log_le_log (hY0 (j + 1)) (hstep j)
    rw [Real.log_rpow hpos, Real.log_mul (mul_pos hC0 (pow_pos hB0 _)).ne' (hY0 j).ne',
      Real.log_mul hC0.ne' (pow_pos hB0 _).ne', Real.log_pow] at hh
    calc
      _ ≤ (χ * (Real.log C + (j : ℝ) * Real.log B + Real.log (Y j))) / χ ^ (j + 1) :=
        div_le_div_of_nonneg_right hh (pow_pos hχ0 _).le
      _ = _ := by
        dsimp [a]
        rw [pow_succ]
        field_simp [hχ0.ne', (pow_pos hχ0 j).ne']
        <;> ring
  have hpartial (j : ℕ) : Real.log (Y j) / χ ^ j ≤
      Real.log (Y 0) + ∑ i ∈ Finset.range j, a i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := (hlogstep j).trans (add_le_add ih le_rfl)
      simpa only [Finset.sum_range_succ, add_assoc] using hh
  intro j
  have hsum : (∑ i ∈ Finset.range j, a i) ≤ A :=
    hs.sum_le_tsum (Finset.range j) (fun i _ => ha i)
  have hh := (hpartial j).trans (add_le_add le_rfl hsum)
  have he := Real.exp_le_exp.mpr hh
  simpa only [Real.rpow_def_of_pos (hY0 j), div_eq_mul_inv, Real.exp_add,
    Real.exp_log (hY0 0), mul_comm] using he


end WeightedCalderon.CriticalRegularity
