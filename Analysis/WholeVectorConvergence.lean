module

public import WholeVectorObservations
public import LpInfinityConvergence

/-!
# Actual almost-everywhere limits and Euclidean bounds for Hm vectors

For m>n/2, strong graph convergence gives full-sequence pointwise convergence
off a null set. All chosen scalar and L-infinity representatives are
identified explicitly; no continuity of an arbitrary representative is used.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter SobolevSpace
open scoped ENNReal Sobolev Topology

noncomputable section

variable {n l m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ae_wholeVectorBase_tendsto (hm : (n : ℝ) < 2*(m : ℝ))
    (U : ℕ → WholeVectorHs n l m) (V : WholeVectorHs n l m)
    (hU : Tendsto U atTop (𝓝 V)) :
    ∀ᵐ x ∂volume, Tendsto (fun j => wholeVectorBase (U j) x) atTop
      (𝓝 (wholeVectorBase V x)) := by
  have hh := ae_tendsto_of_tendsto_Lp_infinity
    (((wholeVectorInfinityCLM hm).continuous.tendsto V).comp hU)
  have he : ∀ᵐ x ∂volume, ∀ j : ℕ,
      wholeVectorInfinityCLM hm (U j) x = wholeVectorBase (U j) x :=
    ae_all_iff.mpr (fun j => wholeVectorInfinityCLM_ae hm (U j))
  filter_upwards [hh,he,wholeVectorInfinityCLM_ae hm V] with x hx hxe hxV
  rw [hxV] at hx
  exact hx.congr (fun j => hxe j)

theorem ae_wholeVectorBase_norm_le (hm : (n : ℝ) < 2*(m : ℝ))
    (U : WholeVectorHs n l m) :
    ∀ᵐ x ∂volume, ‖wholeVectorBase U x‖ ≤ ‖wholeVectorInfinityCLM hm U‖ := by
  have hh : ∀ᵐ x ∂volume, ‖wholeVectorInfinityCLM hm U x‖ ≤
      ‖wholeVectorInfinityCLM hm U‖ := by
    simpa only [← toReal_eLpNorm, ← Lp.norm_def] using
      ae_le_lpNorm_exponent_top (Lp.memLp (wholeVectorInfinityCLM hm U))
  filter_upwards [hh,wholeVectorInfinityCLM_ae hm U] with x hx he
  rwa [he] at hx


end

end WeightedCalderon.Nonlinear
