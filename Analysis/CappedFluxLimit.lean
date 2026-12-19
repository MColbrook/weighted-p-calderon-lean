module

public import CappedRegularizedFlux
public import BregmanBounds

/-!
# Actual removal of the constitutive caps at a fixed gradient

For epsilon->0 and L->infinity, the actual capped flux converges to the
literal p-flux at every fixed gradient, including zero and all real p.
This is a pointwise constitutive limit. It does not assert convergence or
regularity of PDE solutions and supplies no missing uniform gradient bound.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem cappedGradientBase_eq_error (ε L : ℝ) (a : E) (hd : L + ‖a‖ ^ 2 ≠ 0) :
    cappedGradientBase ε L a = (ε + ‖a‖ ^ 2) - (‖a‖ ^ 2) ^ 2 / (L + ‖a‖ ^ 2) := by
  dsimp [cappedGradientBase]
  field_simp [hd]
  <;> ring

theorem tendsto_cappedGradientBase {ι : Type*} {l : Filter ι} {ε L : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (a : E) :
    Tendsto (fun j => cappedGradientBase (ε j) (L j) a) l (𝓝 (‖a‖ ^ 2)) := by
  have hden : Tendsto (fun j => L j + ‖a‖ ^ 2) l atTop :=
    tendsto_atTop_add_const_right _ _ hL
  have hquot : Tendsto (fun j => (‖a‖ ^ 2) ^ 2 / (L j + ‖a‖ ^ 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h := (hε.add (tendsto_const_nhds (x := ‖a‖ ^ 2))).sub hquot
  have heq : (fun j => cappedGradientBase (ε j) (L j) a) =ᶠ[l]
      (fun j => (ε j + ‖a‖ ^ 2) - (‖a‖ ^ 2) ^ 2 / (L j + ‖a‖ ^ 2)) := by
    filter_upwards [hden.eventually_gt_atTop 0] with j hj
    exact cappedGradientBase_eq_error (ε j) (L j) a hj.ne'
  have h' : Tendsto (fun j => (ε j + ‖a‖ ^ 2) - (‖a‖ ^ 2) ^ 2 / (L j + ‖a‖ ^ 2))
      l (𝓝 (‖a‖ ^ 2)) := by simpa only [zero_add, sub_zero] using h
  exact h'.congr' heq.symm

theorem tendsto_cappedRegularizedFlux {ι : Type*} {l : Filter ι} {ε L : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (p γ : ℝ) (a : E) :
    Tendsto (fun j => cappedRegularizedFlux p γ (ε j) (L j) a) l (𝓝 (flux p γ a)) := by
  by_cases ha : a = 0
  · simp only [ha, cappedRegularizedFlux, flux, smul_zero]
    exact tendsto_const_nhds
  have hp := (tendsto_cappedGradientBase hε hL a).rpow_const
    (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne' : ‖a‖ ^ 2 ≠ 0 ∨ 0 ≤ (p - 2) / 2)
  have h := ((tendsto_const_nhds (x := γ)).mul hp).smul (tendsto_const_nhds (x := a))
  simpa only [cappedRegularizedFlux, flux, norm_sq_rpow_half] using h


end WeightedCalderon.CriticalRegularity
