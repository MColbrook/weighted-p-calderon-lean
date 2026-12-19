module

public import CappedHalfPowerBounds
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Joint removal of both regularizations in the true half-power field

For epsilon tending to zero, L tending to infinity and a convergent vector
sequence, the actual capped half-power converges to |a|^(p/2-1)*a for every
real p>1. The zero-vector case uses the uniform positive power bound;
continuity of a negative real power at zero is never assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cappedGradientBase_div_inverse (ε L : ℝ) (hL : 0 < L) (a : E) :
    cappedGradientBase ε L a = ε + ‖a‖ ^ 2 / (1 + ‖a‖ ^ 2 * L⁻¹) := by
  have hd : 0 < L + ‖a‖ ^ 2 := by positivity
  have hd' : 0 < 1 + ‖a‖ ^ 2 * L⁻¹ := by positivity
  unfold cappedGradientBase
  congr 1
  field_simp
  <;> ring

theorem cappedGradientBase_tendsto {α : Type*} {l : Filter α}
    (ε L : α → ℝ) (a : α → E) (v : E)
    (hLpos : ∀ j, 0 < L j)
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun j => cappedGradientBase (ε j) (L j) (a j)) l (𝓝 (‖v‖ ^ 2)) := by
  have hs := ha.norm.pow 2
  have hi : Tendsto (fun j => (L j)⁻¹) l (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hL
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).add (hs.mul hi)
  have hh := hε.add (hs.div hd (by norm_num : (1 : ℝ) + ‖v‖ ^ 2 * 0 ≠ 0))
  simpa only [Pi.div_apply, mul_zero, add_zero, div_one, zero_add,
    ← cappedGradientBase_div_inverse _ _ (hLpos _) _] using! hh

theorem radialPowerMap_halfpower_value (p : ℝ) (a : E) :
    (‖a‖ ^ 2) ^ ((p - 2) / 4) • a = radialPowerMap (p / 2) a := by
  unfold radialPowerMap
  rw [← Real.rpow_natCast_mul (norm_nonneg a)]
  congr 2
  norm_num
  ring

theorem cappedHalfPower_tendsto_of_pos {α : Type*} {l : Filter α}
    (p : ℝ) (hp : 0 < p) (ε L : α → ℝ) (a : α → E) (v : E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun j => cappedHalfPower p (ε j) (L j) (a j)) l (𝓝 (radialPowerMap (p / 2) v)) := by
  have hLpos j : 0 < L j := lt_of_lt_of_le zero_lt_one (hLone j)
  by_cases hv : v = 0
  · subst v
    rw [radialPowerMap_zero]
    have hβ : 0 < min 1 (p / 2) := lt_min zero_lt_one (by linarith)
    have hn0 : Tendsto (fun j => ‖a j‖) l (𝓝 0) := by simpa only [norm_zero] using ha.norm
    have hb2 := hn0.rpow_const_nhds_zero hβ
    have hb1 : Tendsto (fun j => (1 + ‖a j‖ ^ 2) ^ |(p - 2) / 4|) l (𝓝 (1 : ℝ)) := by
      have hh := ((tendsto_const_nhds (x := (1 : ℝ))).add (hn0.pow 2)).rpow_const (p := |(p - 2) / 4|) (Or.inl (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0))
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.one_rpow] using! hh
    have hb : Tendsto (fun j => (1 + ‖a j‖ ^ 2) ^ |(p - 2) / 4| * ‖a j‖ ^ min 1 (p / 2)) l (𝓝 0) := by
      simpa only [mul_zero] using hb1.mul hb2
    exact squeeze_zero_norm (fun j => cappedHalfPower_uniform_norm_bound_of_pos p (ε j) (L j) hp (hεpos j) (hε1 j) (hLone j) (a j)) hb
  · have hb := cappedGradientBase_tendsto ε L a v hLpos hε hL ha
    have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hh := (hb.rpow_const (p := (p - 2) / 4) (Or.inl hn)).smul ha
    simpa only [cappedHalfPower, radialPowerMap_halfpower_value] using! hh

theorem cappedHalfPower_tendsto {α : Type*} {l : Filter α}
    (p : ℝ) (hp : 1 < p) (ε L : α → ℝ) (a : α → E) (v : E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun j => cappedHalfPower p (ε j) (L j) (a j)) l (𝓝 (radialPowerMap (p / 2) v)) :=
  cappedHalfPower_tendsto_of_pos p (by linarith) ε L a v hεpos hε1 hLone hε hL ha


end WeightedCalderon.CriticalRegularity
