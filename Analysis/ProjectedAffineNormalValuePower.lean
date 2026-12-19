module

public import OwnProjectedAffineValue
public import PowerAffineGradientInterpolation

/-! Projected datum Taylor estimates retain an arbitrary actual affine normal
slope. Its contribution cancels exactly, so the genuine quadratic remainder
and all constants are independent of that slope. A true forcing-radius balance
turns the quadratic remainder into the SAME positive value power.
Codex AI; reuses the proved compact datum Taylor bounds. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_projected_affine_normal_value_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0, 0 < K ∧
      ∀ (P : E →L[ℝ] E) (ν : E →L[ℝ] ℝ) (d : ℝ) (u : E → ℝ)
        (x : E) (r Evalue : ℝ), 0 ≤ r →
      (∀ y ∈ ball x r, ‖u y-f (P y)-d*ν y‖ ≤ Evalue) →
      ∀ y ∈ ball x r,
        ‖u y-(f (P x)+d*ν x)-
          (((fderiv ℝ f (P x)).comp P)+d • ν) (y-x)‖ ≤
            Evalue+(K : ℝ)*‖P‖^2*r^2 := by
  obtain ⟨K,hK,hBudget⟩ := exists_smooth_compact_projected_affine_value_budget f hf hfc
  refine ⟨K,hK,?_⟩
  intro P ν d u x r Evalue hr hValue y hy
  have hB := hBudget P (fun z => u z-d*ν z) x r Evalue hr (by
    intro z hz
    convert hValue z hz using 1 <;> congr 1 <;> ring) y hy
  have he :
      u y-(f (P x)+d*ν x)-(((fderiv ℝ f (P x)).comp P)+d • ν) (y-x) =
        (u y-d*ν y)-f (P x)-((fderiv ℝ f (P x)).comp P) (y-x) := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,map_sub]
    ring
  rw [he]
  exact hB

theorem exists_uniform_projected_affine_normal_value_power_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (P : E →L[ℝ] E) (ν : E →L[ℝ] ℝ)
    (Cv Cscale : ℝ) (hCv : 0 ≤ Cv) (hCscale : 0 < Cscale)
    (b : ℝ≥0) (hb : b ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : E → ℝ) (d : ℝ) (x : E) (t R amp : ℝ),
      0 < t → t ≤ R → 0 < amp → Cscale*R ≤ amp →
      (∀ y ∈ ball x t, ‖u y-f (P y)-d*ν y‖ ≤ Cv*amp*t*(t/R)^(b : ℝ)) →
      ∀ y ∈ ball x t,
        ‖u y-(f (P x)+d*ν x)-
          (((fderiv ℝ f (P x)).comp P)+d • ν) (y-x)‖ ≤
            C*amp*t*(t/R)^(b : ℝ) := by
  obtain ⟨K,hK,hBudget⟩ := exists_projected_affine_normal_value_budget f hf hfc
  let C : ℝ := Cv+(K : ℝ)*‖P‖^2/Cscale
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro u d x t R amp ht htR hamp hScale hValue y hy
  have hR : 0 < R := ht.trans_le htR
  have hRscale : R ≤ amp/Cscale := (le_div_iff₀ hCscale).mpr (by nlinarith)
  have hq : 0 ≤ t/R := by positivity
  have hq1 : t/R ≤ 1 := (div_le_one hR).mpr htR
  have hqp : t/R ≤ (t/R)^(b : ℝ) :=
    Real.self_le_rpow_of_le_one hq hq1 (by exact_mod_cast hb)
  have hStep : t ≤ (amp/Cscale)*(t/R)^(b : ℝ) := by
    calc
      t = R*(t/R) := by field_simp
      _ ≤ (amp/Cscale)*(t/R)^(b : ℝ) :=
        mul_le_mul hRscale hqp hq (by positivity)
  have hQuad : (K : ℝ)*‖P‖^2*t^2 ≤
      ((K : ℝ)*‖P‖^2/Cscale)*amp*t*(t/R)^(b : ℝ) := by
    calc
      (K : ℝ)*‖P‖^2*t^2 = ((K : ℝ)*‖P‖^2*t)*t := by ring
      _ ≤ ((K : ℝ)*‖P‖^2*t)*((amp/Cscale)*(t/R)^(b : ℝ)) :=
        mul_le_mul_of_nonneg_left hStep (by positivity)
      _ = _ := by ring
  calc
    _ ≤ Cv*amp*t*(t/R)^(b : ℝ)+(K : ℝ)*‖P‖^2*t^2 :=
      hBudget P ν d u x t (Cv*amp*t*(t/R)^(b : ℝ)) ht.le hValue y hy
    _ ≤ Cv*amp*t*(t/R)^(b : ℝ)+
        ((K : ℝ)*‖P‖^2/Cscale)*amp*t*(t/R)^(b : ℝ) := add_le_add le_rfl hQuad
    _ = _ := by dsimp only [C]; ring

end WeightedCalderon.CriticalRegularity
