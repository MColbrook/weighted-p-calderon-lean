module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A genuine scalar height interpolation: local Holder variation and true
mean-square boundary approximation imply a positive pointwise boundary power.
The test radius is explicitly kappa*t*t^(gamma/(2*n)); every exponent and
constant is derived in the kernel using exact rational arithmetic.
Mathlib ordered-real powers, square roots and field arithmetic reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem exists_power_of_height_holder_and_meanSquare
    (n : ℕ) (hn : 0 < n) (a γ : ℝ≥0) (ha : 0 < a)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    {κ Ci H : ℝ} (hκ : 0 < κ) (hCi : 0 ≤ Ci) (hH : 0 ≤ H) :
    ∃ (b : ℝ≥0) (C : ℝ),0 < b ∧ b < 1 ∧ 0 < C ∧
      ∀ (t Q : ℝ),0 < t → t ≤ 1 → 0 ≤ Q →
      (∀ r : ℝ,0 < r → r ≤ κ*t →
        Q^2 ≤ Ci*(r/t)^(2*(a : ℝ))+H*(t/r)^n*t^(γ : ℝ)) →
      Q ≤ C*t^(b : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hγR : 0 < (γ : ℝ) := by exact_mod_cast hγ
  have hγR1 : (γ : ℝ) < 1 := by exact_mod_cast hγ1
  let η : ℝ := (γ : ℝ)/(2*(n : ℝ))
  have hη : 0 < η := div_pos hγR (by positivity)
  have hηn : η*(n : ℝ)=(γ : ℝ)/2 := by
    dsimp only [η]
    field_simp [hnR.ne']
    <;> ring
  let bR : ℝ := min ((a : ℝ)*η) ((γ : ℝ)/4)
  have hbR : 0 < bR := lt_min (mul_pos haR hη) (by positivity)
  have hbR1 : bR < 1 :=
    (min_le_right _ _).trans_lt (by linarith only [hγR1])
  let b : ℝ≥0 := ⟨bR,hbR.le⟩
  let D : ℝ := Ci*κ^(2*(a : ℝ))+H/(κ^n)
  have hD : 0 ≤ D := add_nonneg
    (mul_nonneg hCi (Real.rpow_nonneg hκ.le _))
    (div_nonneg hH (pow_nonneg hκ.le n))
  let C : ℝ := max (Real.sqrt D) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨b,C,by exact_mod_cast hbR,by exact_mod_cast hbR1,hC,?_⟩
  intro t Q ht ht1 hQ hAll
  let r : ℝ := κ*t*t^η
  have htη : 0 < t^η := Real.rpow_pos_of_pos ht η
  have hr : 0 < r := mul_pos (mul_pos hκ ht) htη
  have hrLimit : r ≤ κ*t :=
    mul_le_of_le_one_right (mul_nonneg hκ.le ht.le)
      (Real.rpow_le_one ht.le ht1 hη.le)
  have hRatio : r/t=κ*t^η := by
    dsimp only [r]
    field_simp [ht.ne']
    <;> ring
  have hInverse : t/r=1/(κ*t^η) := by
    dsimp only [r]
    field_simp [hκ.ne',ht.ne',htη.ne']
    <;> ring
  have hηPower : (t^η)^n=t^((γ : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast ht.le η n,hηn]
  have hγSplit : t^(γ : ℝ)=t^((γ : ℝ)/2)*t^((γ : ℝ)/2) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hErrorBalance : (t/r)^n*t^(γ : ℝ)=(κ^n)⁻¹*t^((γ : ℝ)/2) := by
    rw [hInverse,one_div_pow,mul_pow,hηPower,hγSplit]
    field_simp [(pow_pos hκ n).ne',
      (Real.rpow_pos_of_pos ht ((γ : ℝ)/2)).ne']
    <;> ring
  have hHolderBalance :
      (r/t)^(2*(a : ℝ))=κ^(2*(a : ℝ))*t^(2*(a : ℝ)*η) := by
    rw [hRatio,Real.mul_rpow hκ.le htη.le,← Real.rpow_mul ht.le]
    congr 1
    congr 1
    ring
  have hExp1 : 2*bR ≤ 2*(a : ℝ)*η := by
    have hh : bR ≤ (a : ℝ)*η := min_le_left _ _
    linarith only [hh]
  have hExp2 : 2*bR ≤ (γ : ℝ)/2 := by
    have hh : bR ≤ (γ : ℝ)/4 := min_le_right _ _
    linarith only [hh]
  have hPower1 := Real.rpow_le_rpow_of_exponent_ge ht ht1 hExp1
  have hPower2 := Real.rpow_le_rpow_of_exponent_ge ht ht1 hExp2
  have hSquare : Q^2 ≤ D*t^(2*bR) := by
    calc
      _ ≤ Ci*(r/t)^(2*(a : ℝ))+H*((t/r)^n*t^(γ : ℝ)) :=
        (hAll r hr hrLimit).trans_eq (by ring)
      _ = (Ci*κ^(2*(a : ℝ)))*t^(2*(a : ℝ)*η)+
          (H/(κ^n))*t^((γ : ℝ)/2) := by
        rw [hHolderBalance,hErrorBalance]
        ring
      _ ≤ (Ci*κ^(2*(a : ℝ)))*t^(2*bR)+(H/(κ^n))*t^(2*bR) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hPower1
            (mul_nonneg hCi (Real.rpow_nonneg hκ.le _)))
          (mul_le_mul_of_nonneg_left hPower2 (div_nonneg hH (pow_nonneg hκ.le n)))
      _ = _ := by dsimp only [D]; ring
  have hRootSquare : (Real.sqrt D*t^bR)^2=D*t^(2*bR) := by
    rw [mul_pow,Real.sq_sqrt hD,← Real.rpow_mul_natCast ht.le bR 2]
    congr 1
    norm_num only [Nat.cast_ofNat]
    ring
  have hRootNN : 0 ≤ Real.sqrt D*t^bR :=
    mul_nonneg (Real.sqrt_nonneg D) (Real.rpow_nonneg ht.le _)
  have hBound : Q ≤ Real.sqrt D*t^bR := by
    nlinarith only [hSquare,hRootSquare,hRootNN]
  change Q ≤ C*t^bR
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg ht.le _))

end WeightedCalderon.CriticalRegularity
