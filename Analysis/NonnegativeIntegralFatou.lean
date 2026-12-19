module

public import FiniteLpFatou
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Actual real nonnegative integral Fatou budget with constructed integrability

This is the genuine L1 Fatou theorem specialized to nonnegative real
functions. Actual integrable approximants and their uniform integral
budget construct integrability of the a.e. limit and retain the budget.
Author: Codex AI; reuse Mathlib Fatou through the
previously independently reviewed FiniteLpFatou lemma.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem real_eLpNorm_one_toReal_eq_integral_of_nonneg
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (eLpNorm f 1 μ).toReal = ∫ x, f x ∂μ := by
  have hm : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hi : (∫ x, ‖f x‖ ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    exact Real.norm_of_nonneg hx
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp) hm]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
  rw [hi, ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]

theorem integrable_and_integral_budget_of_nonneg_ae_tendsto
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hfpos : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hgpos : ∀ᵐ x ∂μ, 0 ≤ g x)
    (E0 : ℝ) (hE0 : 0 ≤ E0) (hbudget : ∀ j, (∫ x, f j x ∂μ) ≤ E0)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ E0 := by
  have hmem j : MemLp (f j) 1 μ := memLp_one_iff_integrable.mpr (hf j)
  have hbound j : (eLpNorm (f j) 1 μ).toReal ^ 2 ≤ E0 ^ 2 := by
    rw [real_eLpNorm_one_toReal_eq_integral_of_nonneg μ (f j) (hf j) (hfpos j)]
    exact pow_le_pow_left₀ (integral_nonneg_of_ae (hfpos j)) (hbudget j) 2
  obtain ⟨hgmem, hgsq⟩ := memLp_and_sq_norm_bound_of_ae_tendsto μ (E0 ^ 2) (sq_nonneg E0) hmem hbound hlim
  have hgi : Integrable g μ := memLp_one_iff_integrable.mp hgmem
  have hgnorm : (eLpNorm g 1 μ).toReal ≤ E0 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg hE0).mp hgsq
  exact ⟨hgi, (real_eLpNorm_one_toReal_eq_integral_of_nonneg μ g hgi hgpos).symm.trans_le hgnorm⟩


end WeightedCalderon.CriticalRegularity
