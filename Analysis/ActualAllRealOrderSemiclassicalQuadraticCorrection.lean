module
public import QuadraticCorrectionBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! The literal semiclassical quadratic ball for EVERY real residual order
M>1+d. Constants precede h, and the radius is exactly 2*C2*h^M.
This is a generic Banach calculation; analytic inverse/nonlinear estimates
remain explicit. It does not construct a local Sobolev extension.
Codex AI; genuine Banach-ball inverse is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem exists_actual_positive_rpow_threshold (A q delta : ℝ)
    (hq : 0<q) (hdelta : 0<delta) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,0<h → h ≤ epsilon → A*h^q ≤ delta := by
  have hc : ContinuousAt (fun h : ℝ => A*h^q) 0 :=
    continuousAt_const.mul (Real.continuous_rpow_const hq.le).continuousAt
  obtain ⟨e,he,hsmall⟩ := (Metric.continuousAt_iff.mp hc) delta hdelta
  refine ⟨min 1 (e/2),lt_min zero_lt_one (half_pos he),min_le_left _ _,?_⟩
  intro h hh hhe
  have hdist : dist h 0<e := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hh]
    exact (hhe.trans (min_le_right _ _)).trans_lt (half_lt_self he)
  have ht := hsmall hdist
  have hz : A*(0:ℝ)^q=0 := by rw [Real.zero_rpow hq.ne',mul_zero]
  rw [hz,Real.dist_eq,sub_zero] at ht
  exact (le_abs_self _).trans ht.le

theorem exists_actual_all_real_order_semiclassical_quadratic_correction
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d M C1 C2 L delta : ℝ) (hM : 1+d<M)
    (hC1 : 0 ≤ C1) (hC2 : 0<C2) (hL : 0 ≤ L) (hdelta : 0<delta)
    (R : ℝ → Y →L[ℝ] X) (N : ℝ → X → Y) (f : ℝ → Y)
    (hR : ∀ h : ℝ,0<h → h ≤ 1 → ‖R h‖ ≤ C1/h)
    (hf : ∀ h : ℝ,0<h → h ≤ 1 → ‖R h (f h)‖ ≤ C2*h^M)
    (hN0 : ∀ h : ℝ,0<h → h ≤ 1 → N h 0=0)
    (hN : ∀ h : ℝ,0<h → h ≤ 1 → ∀ rho : ℝ,
      0 ≤ rho → h^(-d)*rho ≤ delta → ∀ u v : X,
      ‖u‖ ≤ rho → ‖v‖ ≤ rho →
      ‖N h u-N h v‖ ≤ (L*h^(-d))*rho*‖u-v‖) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon ≤ 1 ∧
      ∀ h : ℝ,0<h → h ≤ epsilon →
      h^(-d)*(2*C2*h^M) ≤ delta ∧
      (C1/h)*(L*h^(-d))*(2*C2*h^M) ≤ 1/2 ∧
      ∃ u : X,‖u‖ ≤ 2*C2*h^M ∧ ‖u‖ ≤ 2*‖R h (f h)‖ ∧
        u= -R h (f h+N h u) ∧
        ∀ v : X,‖v‖ ≤ 2*C2*h^M → v= -R h (f h+N h v) → v=u := by
  have hMd : 0<M-d := by linarith
  have hM1d : 0<M-1-d := by linarith
  obtain ⟨e0,he0,he01,hsmall0⟩ :=
    exists_actual_positive_rpow_threshold (2*C2) (M-d) delta hMd hdelta
  obtain ⟨e1,he1,he11,hsmall1⟩ :=
    exists_actual_positive_rpow_threshold (2*C1*L*C2) (M-1-d) (1/2)
      hM1d (by norm_num)
  refine ⟨min e0 e1,lt_min he0 he1,(min_le_left _ _).trans he01,?_⟩
  intro h hh hhe
  have hh0 := hhe.trans (min_le_left _ _)
  have hh1 := hhe.trans (min_le_right _ _)
  have hhUnit := hh0.trans he01
  let rho := 2*C2*h^M
  have hrho : 0 ≤ rho := by dsimp [rho]; positivity
  have he0 : h^(-d)*rho=2*C2*h^(M-d) := by
    dsimp [rho]
    rw [show M-d=M+(-d) by ring,Real.rpow_add hh]
    ring
  have he1 : (C1/h)*(L*h^(-d))*rho=2*C1*L*C2*h^(M-1-d) := by
    dsimp [rho]
    rw [show M-1-d=(M+(-d))-1 by ring,Real.rpow_sub_one hh.ne',
      Real.rpow_add hh]
    ring
  have hsmall : h^(-d)*rho ≤ delta := he0.trans_le (hsmall0 h hh hh0)
  have hcontract : (C1/h)*(L*h^(-d))*rho ≤ 1/2 :=
    he1.trans_le (hsmall1 h hh hh1)
  have hData : ‖R h (f h)‖ ≤ rho/2 := by
    simpa [rho,mul_assoc] using hf h hh hhUnit
  have hInv : ‖R h‖*(L*h^(-d))*rho ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hR h hh hhUnit)
        (mul_nonneg hL (Real.rpow_nonneg hh.le _))) hrho).trans hcontract
  obtain ⟨u,hu,hub,heq,hunique⟩ :=
    exists_unique_quadratic_correction_with_norm (R h) (N h) (f h) rho
      (L*h^(-d)) hrho (hN0 h hh hhUnit) hData hInv
      (hN h hh hhUnit rho hrho hsmall)
  exact ⟨hsmall,hcontract,u,hu,hub,heq,hunique⟩

end WeightedCalderon.Nonlinear
end
