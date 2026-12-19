module

public import CRFourier
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Integrable majorants for the parameter-dependent CR Fourier inverse

The singularity is codimension two. A product of two one-dimensional
`abs(x)^(-1/2)` factors controls it away from coordinate hyperplanes,
and polynomial decay makes this product globally integrable. The
one-dimensional bounds below reuse Mathlib's kernel-checked complex-power
integrability and Japanese-bracket estimates.
-/

@[expose] public section

namespace WeightedCalderon.CR

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

theorem intervalIntegrable_abs_rpow (r a b : ℝ) (hr : -1 < r) :
    IntervalIntegrable (fun x : ℝ => |x| ^ r) volume a b := by
  have hc : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (r : ℂ)) volume a b :=
    intervalIntegral.intervalIntegrable_cpow' (by simpa using hr)
  simpa only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs] using hc.norm

theorem locallyIntegrable_abs_rpow (r : ℝ) (hr : -1 < r) :
    LocallyIntegrable (fun x : ℝ => |x| ^ r) volume := by
  intro x
  refine ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (intervalIntegrable_abs_rpow r (x - 1) (x + 1) hr).1

def regularWeight (x : ℝ) : ℝ := 1 / (1 + |x|) ^ 2

def halfWeight (x : ℝ) : ℝ := |x| ^ (-1 / 2 : ℝ) * regularWeight x

theorem regularWeight_pos (x : ℝ) : 0 < regularWeight x := by
  unfold regularWeight
  positivity

theorem regularWeight_continuous : Continuous regularWeight := by
  unfold regularWeight
  exact continuous_const.div ((continuous_const.add continuous_abs).pow 2)
    (fun x => pow_ne_zero 2 (by positivity))

theorem regularWeight_le_one (x : ℝ) : regularWeight x ≤ 1 := by
  unfold regularWeight
  apply (div_le_one (by positivity : 0 < (1 + |x|) ^ 2)).mpr
  nlinarith [abs_nonneg x]

theorem regularWeight_integrable : Integrable regularWeight := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
  have heq : (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ))) = regularWeight := by
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    simp [regularWeight, Real.norm_eq_abs, one_div]
  rw [heq] at h
  exact h

theorem halfWeight_nonneg (x : ℝ) : 0 ≤ halfWeight x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (le_of_lt (regularWeight_pos _))

theorem halfWeight_integrable : Integrable halfWeight := by
  have hmeas : AEStronglyMeasurable halfWeight volume :=
    ((continuous_abs.measurable.pow_const (-1 / 2 : ℝ)).mul
      regularWeight_continuous.measurable).aestronglyMeasurable
  have hloc : LocallyIntegrable halfWeight volume := by
    intro x
    obtain ⟨U, hU, hint⟩ := locallyIntegrable_abs_rpow (-1 / 2) (by norm_num) x
    refine ⟨U, hU, hint.mono' hmeas.restrict ?_⟩
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (halfWeight_nonneg y)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) (regularWeight_le_one y)
  have hO : halfWeight =O[cocompact ℝ] regularWeight := by
    apply IsBigO.of_bound 1
    have ht : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| := by
      simpa only [Real.norm_eq_abs] using
        (tendsto_norm_cocompact_atTop : Tendsto (norm : ℝ → ℝ) (cocompact ℝ) atTop).eventually
          (eventually_ge_atTop (1 : ℝ))
    filter_upwards [ht] with x hx
    have hpow : |x| ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (halfWeight_nonneg x), one_mul,
      Real.norm_eq_abs, abs_of_pos (regularWeight_pos x)]
    exact mul_le_of_le_one_left (le_of_lt (regularWeight_pos x)) hpow
  exact hloc.integrable_of_isBigO_cocompact hO
    ⟨univ, univ_mem, by simpa using regularWeight_integrable⟩

/-- The codimension-two inverse-radius singularity has a product majorant
whose two one-dimensional exponents are strictly above the L1 threshold. -/
theorem inv_plane_norm_le_half_powers (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ ≤ |a| ^ (-1 / 2 : ℝ) * |b| ^ (-1 / 2 : ℝ) := by
  have habpos : 0 < |a| * |b| := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hb)
  have hab : |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), sq_nonneg a, sq_nonneg b]
  have hsqrt := Real.sqrt_le_sqrt hab
  have hsmall : 0 < Real.sqrt (|a| * |b|) := Real.sqrt_pos.mpr habpos
  calc
    _ ≤ (Real.sqrt (|a| * |b|))⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hsmall hsqrt) hsmall).mpr hsqrt
    _ = _ := by
      rw [Real.sqrt_mul (abs_nonneg a), mul_inv_rev,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (abs_nonneg a), Real.rpow_neg (abs_nonneg b),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring

end

end WeightedCalderon.CR
