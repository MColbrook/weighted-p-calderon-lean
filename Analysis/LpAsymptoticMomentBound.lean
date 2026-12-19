module

public import LpUniformMomentBound

/-!
# Literal essential pointwise bound from asymptotic finite-moment budgets

A convergent sequence of actual Lp budgets is enough. Each strictly larger
level is a uniform budget on a true tail, and the proved uniform-moment
theorem applies there. A countable limit gives the sharp limiting bound.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem ae_norm_le_of_asymptotic_finite_moments
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → E)
    (p : ℕ → ℝ) (hp : ∀ j, 0 < p j) (hptop : Tendsto p atTop atTop)
    (B : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hB : Tendsto B atTop (𝓝 C))
    (hmem : ∀ j, MemLp f (ENNReal.ofReal (p j)) μ)
    (hbound : ∀ j, (eLpNorm f (ENNReal.ofReal (p j)) μ).toReal ≤ B j) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hlevel (t : ℝ) (ht : C < t) : ∀ᵐ x ∂μ, ‖f x‖ ≤ t := by
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds ht))
    exact ae_norm_le_of_uniform_finite_moments μ f (fun j => p (j + J)) (fun j => hp (j + J))
      (hptop.comp (tendsto_add_atTop_nat J)) t (hC.trans ht.le)
      (fun j => hmem (j + J)) (fun j => (hbound (j + J)).trans (hJ (j + J) (by omega)).le)
  have hle (j : ℕ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ C + ((j : ℝ) + 1)⁻¹ :=
    hlevel _ (lt_add_of_pos_right _ (inv_pos.mpr (by positivity)))
  have hseq : Tendsto (fun j : ℕ => C + ((j : ℝ) + 1)⁻¹) atTop (𝓝 C) := by
    have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [add_zero, Function.comp_apply] using! tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [ae_all_iff.2 hle] with x hx
  exact ge_of_tendsto hseq (Eventually.of_forall hx)


end WeightedCalderon.CriticalRegularity
