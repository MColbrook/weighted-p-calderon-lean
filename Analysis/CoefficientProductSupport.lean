module

public import CoefficientProductDifferentiation
public import SemiclassicalSobolev

/-!
# Compact support of actual coefficient products and exact Sobolev row assembly

A single genuine compact factor suffices even when the coefficient has
no spatial support bound. The graph norm estimate uses its actual L2
derivative rows and the proved Hilbert graph norm comparison.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} {ι : Type*}

theorem derivativeFactorProduct_hasCompactSupport
    (u : ι → ℝ^n → ℝ) (hc : ∀ j, HasCompactSupport (u j))
    (fs : List (DerivativeFactor n ι)) (hne : fs ≠ []) :
    HasCompactSupport (derivativeFactorProduct u fs) := by
  cases fs with
  | nil => exact (hne rfl).elim
  | cons f fs =>
    rcases f with ⟨j,w⟩
    exact (SobolevSpace.hasCompactSupport_iteratedPartialDeriv (hc j) w).mul_right

theorem coefficientProductValue_hasCompactSupport
    (C : (ℝ^n) × (ℝ^l) → ℝ) (z : ℝ^n → ℝ^l) (v : ι → ℝ^n → ℝ)
    (hc : ∀ j, HasCompactSupport (substitutionFactorInput z v j))
    (t : CoefficientProductTerm n l ι) (hne : t.2 ≠ []) :
    HasCompactSupport (coefficientProductValue C z v t) :=
  (derivativeFactorProduct_hasCompactSupport _ hc t.2 hne).mul_left

theorem actual_smooth_sobolev_norm_le_card_mul_row_bound
    (m : ℕ) (f : ℝ^n → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (D : ℝ) (hrow : ∀ α : List (Fin n), α.length ≤ m →
      lpNorm (PDE.iteratedPartialDeriv α f) 2 volume ≤ D) :
    ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hc‖ ≤
      (Fintype.card (DerivIndex n m) : ℝ) * D := by
  let U := mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hc
  calc
    ‖U‖ ≤ derivativeSum U := norm_le_derivativeSum U
    _ ≤ ∑ _α : DerivIndex n m, D := by
      apply Finset.sum_le_sum
      intro α _
      change ‖((mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hc :
        WkpAmbientOn n m 2 univ) α)‖ ≤ D
      rw [norm_mkWkpSpaceOnOfContDiff_coordinate_eq_eLpNorm_toReal]
      simpa only [domainMeasure, Measure.restrict_univ, toReal_eLpNorm] using
        hrow α.toList α.toList_length_le
    _ = _ := by simp


end

end WeightedCalderon.Nonlinear
