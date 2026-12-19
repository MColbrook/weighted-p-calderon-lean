module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# Uniform finite-moment bounds imply the literal essential pointwise bound

A positive-measure superlevel set gives a genuine lower Lp bound by the
proved Mathlib inequality. As the moment exponents tend to infinity its
measure factor tends to one, contradicting a strictly larger level. The
final countable intersection constructs the actual almost-everywhere bound.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem ae_norm_le_of_uniform_finite_moments
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → E)
    (p : ℕ → ℝ) (hp : ∀ j, 0 < p j) (hptop : Tendsto p atTop atTop)
    (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ j, MemLp f (ENNReal.ofReal (p j)) μ)
    (hbound : ∀ j, (eLpNorm f (ENNReal.ofReal (p j)) μ).toReal ≤ C) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hlevel (t : ℝ) (ht : C < t) : μ {x | t ≤ ‖f x‖} = 0 := by
    by_contra hm
    let s : Set α := {x | t ≤ ‖f x‖}
    have ht0 : 0 ≤ t := hC.trans ht.le
    have hs0 : 0 < (μ s).toReal := ENNReal.toReal_pos hm (measure_ne_top μ s)
    have hmoment (j : ℕ) : t * (μ s).toReal ^ ((p j)⁻¹) ≤ C := by
      have hp0 : ENNReal.ofReal (p j) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hp j)
      have h := le_eLpNorm_of_bddBelow (μ := μ) hp0 ENNReal.ofReal_ne_top
        (f := f) (s := s) (⟨t, ht0⟩ : NNReal) (Eventually.of_forall fun x hx => by
          change t ≤ ‖f x‖
          exact hx)
      have hr := ENNReal.toReal_mono (hmem j).eLpNorm_ne_top h
      simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hp j).le, one_div] at hr
      simpa only [ENNReal.toReal_rpow] using! hr.trans (hbound j)
    have hinv : Tendsto (fun j => (p j)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hptop
    have hpow : Tendsto (fun j => (μ s).toReal ^ ((p j)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Real.rpow_zero] using
        (tendsto_const_nhds (x := (μ s).toReal)).rpow hinv (Or.inl hs0.ne')
    have hleft : Tendsto (fun j => t * (μ s).toReal ^ ((p j)⁻¹)) atTop (𝓝 t) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hpow
    have htC : t ≤ C := le_of_tendsto hleft (Eventually.of_forall hmoment)
    exact (not_le_of_gt ht) htC
  have hle (j : ℕ) : ∀ᵐ x ∂μ, ‖f x‖ < C + ((j : ℝ) + 1)⁻¹ := by
    rw [ae_iff]
    simpa only [not_lt] using hlevel (C + ((j : ℝ) + 1)⁻¹) (lt_add_of_pos_right _ (inv_pos.mpr (by positivity)))
  have hseq : Tendsto (fun j : ℕ => C + ((j : ℝ) + 1)⁻¹) atTop (𝓝 C) := by
    have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [add_zero, Function.comp_apply] using! tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [ae_all_iff.2 hle] with x hx
  exact ge_of_tendsto hseq (Eventually.of_forall fun j => (hx j).le)


end WeightedCalderon.CriticalRegularity
