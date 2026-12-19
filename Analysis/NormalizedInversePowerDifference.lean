module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Exact real-power algebra for a uniformly normalized inverse-power model.
All constants and bounds are symbolic and ordinary-kernel checked.
Codex AI; Mathlib Apache-2.0 ordered-ring and power proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem abs_pow_difference_le_normalized (a b L : ℝ) (hL : 1≤L)
    (ha : |a|≤L) (hb : |b|≤L) (k : ℕ) :
    |a^k-b^k|≤(k : ℝ)*L^k*|a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : a^(k+1)-b^(k+1)=a^k*(a-b)+(a^k-b^k)*b := by
      rw [pow_succ,pow_succ]
      ring
    rw [he]
    calc
      _ ≤ |a^k*(a-b)|+|(a^k-b^k)*b| := abs_add_le _ _
      _ = |a^k| *|a-b|+|a^k-b^k| *|b| := by rw [abs_mul,abs_mul]
      _ ≤ L^k*|a-b|+((k : ℝ)*L^k*|a-b|)*L :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) ha k) (abs_nonneg _))
          (mul_le_mul ih hb (abs_nonneg _) (by positivity))
      _ ≤ L^(k+1)*|a-b|+((k : ℝ)*L^k*|a-b|)*L :=
        add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hL (Nat.le_succ k)) (abs_nonneg _)) le_rfl
      _ = ((k+1 : ℕ) : ℝ)*L^(k+1)*|a-b| := by
        rw [pow_succ]
        push_cast
        ring

theorem normalized_inverse_power_difference_bound
    (k : ℕ) (r u v c B : ℝ) (hr : 0<r) (hc : 0<c) (hB : 0≤B)
    (hu : c*r≤u) (hv : c*r≤v) (hgap : |u-v|≤B*r^2) :
    r^k*|(u^k)⁻¹-(v^k)⁻¹|≤
      (k : ℝ)*(max 1 c⁻¹)^k*(B/c^2)*r := by
  have hu0 : 0<u := (mul_pos hc hr).trans_le hu
  have hv0 : 0<v := (mul_pos hc hr).trans_le hv
  have ha : |r/u|≤max 1 c⁻¹ := by
    rw [abs_of_pos (div_pos hr hu0)]
    apply le_trans _ (le_max_right _ _)
    rw [← one_div]
    apply (div_le_div_iff₀ hu0 hc).mpr
    simpa only [one_mul,mul_one,mul_comm] using hu
  have hb : |r/v|≤max 1 c⁻¹ := by
    rw [abs_of_pos (div_pos hr hv0)]
    apply le_trans _ (le_max_right _ _)
    rw [← one_div]
    apply (div_le_div_iff₀ hv0 hc).mpr
    simpa only [one_mul,mul_one,mul_comm] using hv
  have hab : |r/u-r/v|≤(B/c^2)*r := by
    have he : r/u-r/v=r*(v-u)/(u*v) := by
      field_simp [hu0.ne',hv0.ne'] <;> ring
    rw [he,abs_div,abs_mul,abs_of_pos hr,abs_sub_comm,
      abs_of_pos (mul_pos hu0 hv0)]
    have hp : c^2*r^2≤u*v := by
      have hh := mul_le_mul hu hv (mul_nonneg hc.le hr.le) hu0.le
      exact (by convert hh using 1 <;> ring)
    calc
      _ ≤ r*(B*r^2)/(u*v) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hr.le)
          (mul_nonneg hu0.le hv0.le)
      _ ≤ (B/c^2)*r := by
        apply (div_le_iff₀ (mul_pos hu0 hv0)).mpr
        have hh := mul_le_mul_of_nonneg_left hp
          (by positivity : 0≤(B/c^2)*r)
        exact (by convert hh using 1 <;> field_simp [hc.ne'] <;> ring)
  have hp := abs_pow_difference_le_normalized (r/u) (r/v) (max 1 c⁻¹)
    (le_max_left _ _) ha hb k
  have he : (r/u)^k-(r/v)^k=r^k*((u^k)⁻¹-(v^k)⁻¹) := by
    simp only [div_pow,div_eq_mul_inv]
    ring
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hr.le k)] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left hab
    (by positivity : 0≤(k : ℝ)*(max 1 c⁻¹)^k)).trans_eq (by ring))

end WeightedCalderon.DistributionRegularity
end
