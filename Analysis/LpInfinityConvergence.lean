module

public import FiniteEuclideanLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Full-sequence almost-everywhere convergence from L-infinity convergence

The proof uses the actual essential-supremum norm bound and countably many
almost-everywhere equalities. No pointwise representative convention is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Filter
open scoped ENNReal Topology

theorem ae_tendsto_of_tendsto_Lp_infinity
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : ℕ → Lp E ∞ μ} {u : Lp E ∞ μ}
    (hf : Tendsto f atTop (𝓝 u)) :
    ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)) := by
  have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖f j x-u x‖ ≤ ‖f j-u‖ := by
    have hh : ∀ᵐ x ∂μ, ‖(f j-u) x‖ ≤ ‖f j-u‖ := by
      simpa only [← toReal_eLpNorm, ← Lp.norm_def] using
        ae_le_lpNorm_exponent_top (Lp.memLp (f j-u))
    filter_upwards [hh,Lp.coeFn_sub (f j) u] with x hx hsub
    simpa only [hsub,Pi.sub_apply] using hx
  have hnorm : Tendsto (fun j => ‖f j-u‖) atTop (𝓝 (0 : ℝ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf
  filter_upwards [ae_all_iff.mpr hb] with x hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun j => norm_nonneg (f j x-u x)) hx hnorm)


end WeightedCalderon.Nonlinear
