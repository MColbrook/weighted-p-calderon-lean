module
public import QuantitativePoleCutoff
import Mathlib.Tactic

/-! Actual uniform jets of an arbitrary smooth test times a fixed scaled pole
cutoff, with the precise r^(-j) loss through order two. No cancelled-value
hypothesis is needed. This is used with quadratically vanishing coefficients.
New AI proof Codex AI; attributed cutoff and Mathlib tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem poleCutoff_uniform_product_jets
    (beta : E → ℝ) (hb : ContDiff ℝ ∞ beta)
    (C : ℝ) (hC : 0≤C)
    (hCb : ∀ j≤2,∀ x,‖iteratedFDeriv ℝ j beta x‖≤C)
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (B : ℝ) (hB : 0≤B)
    (hBp : ∀ j≤2,∀ x,‖iteratedFDeriv ℝ j phi x‖≤B)
    (q : E) (r : ℝ) (hr : 0<r) (hr1 : r≤1)
    (j : ℕ) (hj : j≤2) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => phi y*poleCutoff beta q r y) x‖≤
      4*B*C*(r⁻¹)^j := by
  let kappa : E → ℝ := poleCutoff beta q r
  have hk : ContDiff ℝ ∞ kappa := poleCutoff_contDiff beta hb q r
  have hu : 1≤r⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hr1 (inv_nonneg.mpr hr.le)
    simpa only [inv_mul_cancel₀ hr.ne',mul_one] using hh
  have hMul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hphi hk x (n := j) (by simp)
  have ht (i : ℕ) (hi : i∈Finset.range (j+1)) :
      (j.choose i : ℝ)*‖iteratedFDeriv ℝ i phi x‖*
        ‖iteratedFDeriv ℝ (j-i) kappa x‖≤
      (j.choose i : ℝ)*B*C*(r⁻¹)^j := by
    have hij : i≤j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hip : i≤2 := hij.trans hj
    have hjip : j-i≤2 := (Nat.sub_le _ _).trans hj
    have hc : ‖iteratedFDeriv ℝ (j-i) kappa x‖≤C*(r⁻¹)^(j-i) :=
      poleCutoff_norm_iteratedFDeriv_le beta hb C hCb q r hr (j-i) hjip x
    calc
      _ ≤ (j.choose i : ℝ)*B*(C*(r⁻¹)^(j-i)) := by
        gcongr
        · exact hBp i hip x
      _ = ((j.choose i : ℝ)*B*C)*(r⁻¹)^(j-i) := by ring
      _ ≤ ((j.choose i : ℝ)*B*C)*(r⁻¹)^j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.sub_le _ _))
          (by positivity)
  have hChoose : (∑ i∈Finset.range (j+1),(j.choose i : ℝ))≤4 := by
    interval_cases j <;> norm_num [Finset.sum_range_succ]
  change ‖iteratedFDeriv ℝ j (fun y => phi y*kappa y) x‖≤_
  calc
    _ ≤ ∑ i∈Finset.range (j+1),(j.choose i : ℝ)*‖iteratedFDeriv ℝ i phi x‖*
        ‖iteratedFDeriv ℝ (j-i) kappa x‖ := hMul
    _ ≤ ∑ i∈Finset.range (j+1),(j.choose i : ℝ)*B*C*(r⁻¹)^j :=
      Finset.sum_le_sum ht
    _ = (∑ i∈Finset.range (j+1),(j.choose i : ℝ))*(B*C*(r⁻¹)^j) := by
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ 4*(B*C*(r⁻¹)^j) :=
      mul_le_mul_of_nonneg_right hChoose (by positivity)
    _ = 4*B*C*(r⁻¹)^j := by ring

end WeightedCalderon.DistributionRegularity
