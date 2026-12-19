module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# A proved energy-to-Moser recurrence comparison

The additive volume contribution and literal nonnegative previous moment
are absorbed into a true superlinear recurrence with geometric coefficients.
This is real arithmetic; it does not assume or encode a PDE estimate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem energy_to_moser_recurrence (μ K C B χ E Enew I A : ℝ) (j : ℕ)
    (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hC : 1 ≤ C) (hB : 1 ≤ B) (hχ : 1 ≤ χ)
    (hE : μ + 1 ≤ E) (hI0 : 0 ≤ I) (hIE : I ≤ E) (hA0 : 0 ≤ A)
    (hA : A ≤ C * B ^ j)
    (hnew : Enew ≤ μ + 1 + K * (μ + (A * I) ^ χ)) :
    Enew ≤ (((2 + 2 * K) * C) * B ^ j * E) ^ χ := by
  let Z := C * B ^ j * E
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hBj : 1 ≤ B ^ j := one_le_pow₀ hB
  have hCB : 1 ≤ C * B ^ j := by nlinarith
  have hZE : E ≤ Z := by dsimp [Z]; nlinarith only [mul_nonneg (sub_nonneg.mpr hCB) hE0]
  have hZ1 : 1 ≤ Z := hE1.trans hZE
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ1
  have hAI : A * I ≤ Z := mul_le_mul hA hIE hI0 (zero_le_one.trans hCB)
  have hpow := Real.rpow_le_rpow (mul_nonneg hA0 hI0) hAI (zero_le_one.trans hχ)
  have hself : Z ≤ Z ^ χ := Real.self_le_rpow_of_one_le hZ1 hχ
  have hμpow : μ ≤ Z ^ χ := (show μ ≤ E by linarith).trans (hZE.trans hself)
  have hμ1pow : μ + 1 ≤ Z ^ χ := hE.trans (hZE.trans hself)
  have hbase : Enew ≤ (1 + 2 * K) * Z ^ χ := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hμpow hpow) hK
    nlinarith only [hnew, hh, hμ1pow]
  have hT : 1 ≤ 2 + 2 * K := by linarith
  have hTp : 1 + 2 * K ≤ (2 + 2 * K) ^ χ := by
    exact (by linarith : 1 + 2 * K ≤ 2 + 2 * K).trans (Real.self_le_rpow_of_one_le hT hχ)
  calc
    _ ≤ (2 + 2 * K) ^ χ * Z ^ χ :=
      hbase.trans (mul_le_mul_of_nonneg_right hTp (Real.rpow_nonneg hZ0 _))
    _ = ((2 + 2 * K) * Z) ^ χ := (Real.mul_rpow (zero_le_one.trans hT) hZ0).symm
    _ = _ := by dsimp [Z]; congr 1; ring


end WeightedCalderon.CriticalRegularity
