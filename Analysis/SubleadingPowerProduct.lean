module
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic
/-! A subleading Newtonian-product majorant in every dimension n=m+3.
The triangle inequality and natural powers dominate the product of two
Riesz-2 kernels by a Riesz-1 sum times (2/dist(x,q))^(n-3).
Its integrated O(dist^(3-n)) is sufficient for a leading-ratio limit.
No PDE, source, integrability or numerical certificate is assumed here.
Mathlib Apache-2.0; new argument Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory Metric
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem reciprocal_power_product_one_side
    (m : ℕ) (a b r : ℝ) (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (hab : a≤b) (htri : r≤a+b) :
    1/(a^(m+1)*b^(m+1)) ≤ (2/r)^m/a^(m+2) := by
  have hrb : r≤2*b := by linarith
  have hpow : r^m≤(2*b)^m := pow_le_pow_left₀ hr.le hrb m
  rw [mul_pow] at hpow
  have hcore : a*r^m≤(2 : ℝ)^m*b^(m+1) := by
    calc
      _ ≤ b*((2 : ℝ)^m*b^m) := mul_le_mul hab hpow (pow_nonneg hr.le _) hb.le
      _ = _ := by rw [pow_succ];ring
  have hcore' : a≤(2/r)^m*b^(m+1) := by
    rw [div_pow,div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hr _)).mpr hcore
  apply (div_le_div_iff₀ (mul_pos (pow_pos ha _) (pow_pos hb _)) (pow_pos ha _)).mpr
  calc
    _ = a^(m+1)*a := by rw [show m+2=(m+1)+1 by omega,pow_succ];ring
    _ ≤ a^(m+1)*((2/r)^m*b^(m+1)) :=
      mul_le_mul_of_nonneg_left hcore' (pow_nonneg ha.le _)
    _ = _ := by ring

theorem reciprocal_power_product_le_subleading
    (m : ℕ) (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hr : 0<r)
    (htri : r≤a+b) :
    1/(a^(m+1)*b^(m+1)) ≤
      (2/r)^m*(1/a^(m+2)+1/b^(m+2)) := by
  have hA : 0≤(2/r)^m := pow_nonneg (by positivity) _
  have hIA : 0≤1/a^(m+2) := by positivity
  have hIB : 0≤1/b^(m+2) := by positivity
  by_cases ha0 : a=0
  · simp only [ha0,zero_pow (by omega : m+1≠0),zero_mul,div_zero]
    positivity
  by_cases hb0 : b=0
  · simp only [hb0,zero_pow (by omega : m+1≠0),mul_zero,div_zero]
    positivity
  have hap : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases le_total a b with hab | hba
  · have hh := reciprocal_power_product_one_side m a b r hap hbp hr hab htri
    calc
      _ ≤ (2/r)^m/a^(m+2) := hh
      _ ≤ _ := by
        rw [mul_add]
        simpa only [div_eq_mul_inv,one_mul] using
          le_add_of_nonneg_right (mul_nonneg hA hIB)
  · have hh := reciprocal_power_product_one_side m b a r hbp hap hr hba
      (by linarith)
    calc
      _ = 1/(b^(m+1)*a^(m+1)) := by rw [mul_comm (a^(m+1))]
      _ ≤ (2/r)^m/b^(m+2) := hh
      _ ≤ _ := by
        rw [mul_add]
        simpa only [div_eq_mul_inv,one_mul] using
          le_add_of_nonneg_left (mul_nonneg hA hIA)

theorem newtonian_product_le_riesz_one_sum
    {E : Type*} [MetricSpace E] (m : ℕ) (x q y : E) (hxq : x≠q) :
    ((dist x y)^(m+1))⁻¹ * ((dist y q)^(m+1))⁻¹ ≤
      (2/dist x q)^m*(((dist x y)^(m+2))⁻¹+((dist y q)^(m+2))⁻¹) := by
  simpa only [one_div,mul_inv] using
    reciprocal_power_product_le_subleading m (dist x y) (dist y q) (dist x q)
      dist_nonneg dist_nonneg (dist_pos.mpr hxq) (dist_triangle x y q)

end WeightedCalderon.DistributionRegularity
