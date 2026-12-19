module

public import AffineGradientInterpolation

/-! Actual affine value power errors give a quantitative positive gradient
power error. The step length is chosen from the actual radius ratio and the
two exponents. Reuses Root's proved Taylor/operator-norm interpolation; no
gradient-closeness certificate is an input. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Metric Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_gradient_power_error_of_affine_value_power
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ch Cv : ℝ) (hCh : 0 ≤ Ch) (hCv : 0 ≤ Cv)
    (a b : ℝ≥0) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ (γ : ℝ≥0) (K : ℝ), 0 < γ ∧ γ < 1 ∧ 0 ≤ K ∧
      ∀ (u : E → ℝ) (φ : E →L[ℝ] ℝ) (c : ℝ) (x : E)
        (t R amp : ℝ) (ht : 0 < t) (_htR : t ≤ R) (hamp : 0 < amp),
      (∀ y ∈ ball x t, DifferentiableAt ℝ u y) →
      HolderOnWith ⟨Ch*amp/t^(a : ℝ), by positivity⟩ a (fderiv ℝ u) (ball x t) →
      (∀ y ∈ ball x t,
        ‖u y-c-φ (y-x)‖ ≤ Cv*amp*t*(t/R)^(b : ℝ)) →
      ‖fderiv ℝ u x-φ‖ ≤ K*amp*(t/R)^(γ : ℝ) := by
  classical
  let e : ℝ := (b : ℝ)/((a : ℝ)+1)
  let γ : ℝ≥0 := a*b/(a+1)
  have he : 0 < e := by dsimp only [e]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    apply (div_lt_one (by positivity : (0 : ℝ≥0) < a+1)).mpr
    have hh : a*b < a := by simpa only [mul_one] using mul_lt_mul_of_pos_left hb1 ha
    exact hh.trans (lt_add_one a)
  have hγcoe : (γ : ℝ) = (a : ℝ)*e := by
    simp only [γ,e,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
    ring
  have hexp : (b : ℝ)-e = (γ : ℝ) := by
    rw [hγcoe]
    dsimp only [e]
    field_simp
    ring
  refine ⟨γ,4*Cv+Ch,hγ,hγ1,by positivity,?_⟩
  intro u φ c x t R amp ht htR hamp hDiff hHolder hValue
  have hR : 0 < R := ht.trans_le htR
  let q : ℝ := t/R
  have hq : 0 < q := div_pos ht hR
  have hq1 : q ≤ 1 := (div_le_one hR).mpr htR
  have hqe : 0 < q^e := Real.rpow_pos_of_pos hq _
  have hqe1 : q^e ≤ 1 := Real.rpow_le_one hq.le hq1 he.le
  let s : ℝ := (t/2)*q^e
  have hs : 0 < s := by dsimp only [s]; positivity
  have hst : s < t := by
    have hh := mul_le_mul_of_nonneg_left hqe1 (by positivity : 0 ≤ t/2)
    dsimp only [s]
    nlinarith
  let Ev : ℝ := Cv*amp*t*q^(b : ℝ)
  have hEv : 0 ≤ Ev := by dsimp only [Ev]; positivity
  have hBase := norm_affine_gradient_sub_le_of_holder u φ c x s t Ev
    ⟨Ch*amp/t^(a : ℝ),by positivity⟩ a hs hst hEv hDiff hHolder hValue
  have hFirst : 2*Ev/s = (4*Cv)*amp*q^(γ : ℝ) := by
    have hp : q^(b : ℝ)/q^e = q^(γ : ℝ) := by rw [←Real.rpow_sub hq,hexp]
    calc
      2*Ev/s = (4*Cv)*amp*(q^(b : ℝ)/q^e) := by
        dsimp only [Ev,s]
        field_simp
        ring
      _ = _ := by rw [hp]
  have hsBound : s ≤ t*q^e := by
    dsimp only [s]
    exact mul_le_mul_of_nonneg_right (by linarith : t/2 ≤ t) hqe.le
  have hPow : s^(a : ℝ) ≤ t^(a : ℝ)*q^(γ : ℝ) := by
    have hh := Real.rpow_le_rpow hs.le hsBound a.coe_nonneg
    rw [Real.mul_rpow ht.le hqe.le,←Real.rpow_mul hq.le] at hh
    simpa only [mul_comm e (a : ℝ),←hγcoe] using hh
  have hSecond : (Ch*amp/t^(a : ℝ))*s^(a : ℝ) ≤ Ch*amp*q^(γ : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ Ch*amp/t^(a : ℝ))).trans_eq
    field_simp
  change ‖fderiv ℝ u x-φ‖ ≤ 2*Ev/s+(Ch*amp/t^(a : ℝ))*s^(a : ℝ) at hBase
  rw [hFirst] at hBase
  have hh : ‖fderiv ℝ u x-φ‖ ≤
      (4*Cv)*amp*q^(γ : ℝ)+Ch*amp*q^(γ : ℝ) := by
    linarith only [hBase,hSecond]
  exact hh.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
