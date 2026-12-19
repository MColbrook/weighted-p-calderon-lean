module

public import Mathlib

/-!
# Actual smooth bounded truncations with slope bounded by one

The concrete family is T_k(x)=(k+1) arctan(x/(k+1)). Every member fixes
zero, is smooth, is bounded, and is one-Lipschitz. Its actual derivative
is 1/(1+(x/(k+1))²), and T_k(x) tends to x for every real x.
All constants and limits are actual real expressions. The arctangent and
derivative-limit proofs are reused from pinned Mathlib (Apache-2.0).
Author of this family and its verification: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundedTruncation

open Filter
open scoped Topology

def radius (k : ℕ) : ℝ := (k : ℝ) + 1

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

def value (k : ℕ) (x : ℝ) : ℝ := radius k * Real.arctan (x / radius k)

def slope (k : ℕ) (x : ℝ) : ℝ := 1 / (1 + (x / radius k) ^ 2)

theorem hasDerivAt_value (k : ℕ) (x : ℝ) :
    HasDerivAt (value k) (slope k x) x := by
  have hr := (radius_pos k).ne'
  have hd := ((Real.hasDerivAt_arctan (x / radius k)).comp x
    ((hasDerivAt_id x).div_const (radius k))).const_mul (radius k)
  convert hd using 1
  · rfl
  · dsimp [slope]
    field_simp

theorem contDiff_value (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (value k) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))

theorem continuous_slope (k : ℕ) : Continuous (slope k) := by
  unfold slope
  exact continuous_const.div
    (continuous_const.add ((continuous_id.div_const (radius k)).pow 2))
    (fun x ↦ ne_of_gt (by positivity : 0 < 1 + (x / radius k) ^ 2))

theorem value_zero (k : ℕ) : value k 0 = 0 := by simp [value]

theorem abs_slope_le_one (k : ℕ) (x : ℝ) : |slope k x| ≤ 1 := by
  rw [abs_of_pos (by unfold slope; positivity)]
  apply (div_le_iff₀ (by positivity : 0 < 1 + (x / radius k) ^ 2)).mpr
  nlinarith [sq_nonneg (x / radius k)]

theorem lipschitz_value (k : ℕ) : LipschitzWith 1 (value k) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    exact (hasDerivAt_value k x).differentiableAt
  · intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
      Real.norm_eq_abs, (hasDerivAt_value k x).deriv]
    exact abs_slope_le_one k x

theorem abs_value_le (k : ℕ) (x : ℝ) : |value k x| ≤ |x| := by
  have h := (lipschitz_value k).dist_le_mul x 0
  simpa only [value_zero, sub_zero, Real.dist_eq, NNReal.coe_one, one_mul] using h

theorem abs_value_le_bound (k : ℕ) (x : ℝ) :
    |value k x| ≤ radius k * (Real.pi / 2) := by
  have ht : |Real.arctan (x / radius k)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  simpa only [value, abs_mul, abs_of_pos (radius_pos k)] using
    mul_le_mul_of_nonneg_left ht (radius_pos k).le

theorem tendsto_value (x : ℝ) : Tendsto (fun k ↦ value k x) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst x
    simpa only [value_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  have hR : Tendsto radius atTop atTop := by
    exact tendsto_atTop_mono
      (fun k : ℕ ↦ show (k : ℝ) ≤ radius k by unfold radius; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop)
  have harg0 : Tendsto (fun k ↦ x / radius k) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hR).const_mul x
  have harg : Tendsto (fun k ↦ x / radius k) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨harg0, Eventually.of_forall fun k ↦ ?_⟩
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      div_ne_zero hx (radius_pos k).ne'
  have hs : Tendsto (fun k ↦ (x / radius k)⁻¹ * Real.arctan (x / radius k))
      atTop (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def, Real.arctan_zero, smul_eq_mul] using
      (Real.hasDerivAt_arctan 0).tendsto_slope_zero.comp harg
  have hm := hs.const_mul x
  convert hm using 1
  · funext k
    unfold value
    field_simp [hx, (radius_pos k).ne']
  · simp

end WeightedCalderon.BoundedTruncation
