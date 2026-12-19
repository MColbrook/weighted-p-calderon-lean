module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Actual integrability from bounded nonnegative integral approximants

This is a direct Fatou proof, reusing Mathlib's kernel-checked lower
Lebesgue integral theorem. It works on an arbitrary measure space and
proves both integrability of the actual limit and its real integral bound.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integrable_limit_of_nonnegative_integral_bound
    (f : X → ℝ) (g : ℕ → X → ℝ) (ℓ : ℝ)
    (hfm : AEStronglyMeasurable f μ) (hfpos : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hgi : ∀ n, Integrable (g n) μ) (hgpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ g n x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hbound : ∀ n, (∫ x, g n x ∂μ) ≤ ℓ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ℓ := by
  have hfatou : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hpoint] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' (fun n => (hgi n).aemeasurable.ennreal_ofReal)
  have hupper (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x) ∂μ) ≤ ENNReal.ofReal ℓ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (hgpos n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hfatou' : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal ℓ := by
    refine hfatou.trans ?_
    have hlim : liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal ℓ) atTop :=
      liminf_le_liminf (Eventually.of_forall hupper)
    simpa only [liminf_const] using hlim
  have hfi : Integrable f μ := ⟨hfm,
    (hasFiniteIntegral_iff_ofReal hfpos).mpr
      (lt_of_le_of_lt hfatou' ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  have hℓ : 0 ≤ ℓ := (integral_nonneg_of_ae (hgpos 0)).trans (hbound 0)
  apply (ENNReal.ofReal_le_ofReal_iff hℓ).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hfi hfpos]

end WeightedCalderon

end
