module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic

/-!
# Actual radial power homeomorphism for every positive exponent

The map |a|^(q-1)*a is total at zero and continuous there by its exact norm
|a|^q. Its genuine inverse is the reciprocal-exponent power map. This
includes the nonlinear p-gradient half-power map for every real p>1.
Author: Codex AI; Mathlib real-power reuse.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialPowerMap (q : ℝ) (a : E) : E := ‖a‖ ^ (q - 1) • a

theorem radialPowerMap_zero (q : ℝ) : radialPowerMap q (0 : E) = 0 := by
  simp only [radialPowerMap, smul_zero]

theorem radialPowerMap_norm (q : ℝ) (hq : 0 < q) (a : E) :
    ‖radialPowerMap q a‖ = ‖a‖ ^ q := by
  by_cases ha : a = 0
  · simp only [ha, radialPowerMap_zero, norm_zero, Real.zero_rpow hq.ne']
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [radialPowerMap, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn _)]
  calc
    _ = ‖a‖ ^ (q - 1) * ‖a‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

theorem radialPowerMap_continuous (q : ℝ) (hq : 0 < q) :
    Continuous (radialPowerMap q : E → E) := by
  apply continuous_iff_continuousAt.2
  intro a
  by_cases ha : a = 0
  · subst a
    change Tendsto (radialPowerMap q : E → E) (𝓝 0) (𝓝 (radialPowerMap q 0))
    rw [radialPowerMap_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simp only [radialPowerMap_norm q hq]
    have hn0 : Tendsto (norm : E → ℝ) (𝓝 0) (𝓝 0) := by simpa only [norm_zero] using continuous_norm.tendsto (0 : E)
    exact hn0.rpow_const_nhds_zero hq
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hn)).smul continuousAt_id

theorem radialPowerMap_inverse (q : ℝ) (hq : 0 < q) (a : E) :
    radialPowerMap q⁻¹ (radialPowerMap q a) = a := by
  by_cases ha : a = 0
  · simp only [ha, radialPowerMap_zero]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [radialPowerMap, radialPowerMap_norm q hq,
    radialPowerMap, smul_smul, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
  have he : q * (q⁻¹ - 1) + (q - 1) = 0 := by field_simp [hq.ne']; ring
  rw [he, Real.rpow_zero, one_smul]

def radialPowerHomeomorph (q : ℝ) (hq : 0 < q) : E ≃ₜ E where
  toFun := radialPowerMap q
  invFun := radialPowerMap q⁻¹
  left_inv := radialPowerMap_inverse q hq
  right_inv := by
    intro a
    simpa only [inv_inv] using radialPowerMap_inverse q⁻¹ (inv_pos.mpr hq) a
  continuous_toFun := radialPowerMap_continuous q hq
  continuous_invFun := radialPowerMap_continuous q⁻¹ (inv_pos.mpr hq)


end WeightedCalderon.CriticalRegularity
