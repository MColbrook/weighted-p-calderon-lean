module
public import ExteriorCappedLoad

/-! True exterior-test coefficient budgets uniform in the TEST cap.
The actual smooth-transition derivative has compactly supported slope and
one genuine global bound. The actual radial cap ratio lies in [0,1].
Together these prove a linear-in-power coefficient budget before every
positive test cap tau and every vector, without any unknown gradient cap.
This does not assert uniformity of the ORIGINAL capped PDE coefficients.
Reuse Mathlib compact slope/constant derivative and attributed true capped
longitudinal estimate. New assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open Set Filter
open WeightedCalderon.CriticalRegularity
open scoped NNReal ContDiff Topology InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem smoothTransition_deriv_zero_outside {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t=0 := by
  rcases ht with ht|ht
  · have heq : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv
  · have heq : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq).deriv

 theorem exists_smoothTransition_deriv_global_bound :
    ∃ D : ℝ,0 < D ∧ ∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧
      deriv Real.smoothTransition t ≤ D := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn : ContinuousOn (deriv Real.smoothTransition) (Icc (0 : ℝ) 1))
  refine ⟨|B|+1,by positivity,fun t => ⟨smoothTransition_deriv_nonneg t,?_⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hb : |deriv Real.smoothTransition t| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB t ht
    exact (le_abs_self _).trans (hb.trans ((le_abs_self B).trans (by linarith)))
  · have ho : t < 0 ∨ 1 < t := by
      by_cases h0 : t < 0
      · exact Or.inl h0
      · right
        by_contra hn
        exact ht ⟨le_of_not_gt h0,le_of_not_gt hn⟩
    rw [smoothTransition_deriv_zero_outside ho]
    positivity

 theorem capped_power_radial_ratio_bounds {n : ℕ} (τ : ℝ) (hτ : 0 < τ)
    (a : EuclideanSpace ℝ (Fin n)) :
    0 ≤ τ^2*‖a‖^2/((τ+‖a‖^2)^2*cappedGradientBase 1 τ a) ∧
      τ^2*‖a‖^2/((τ+‖a‖^2)^2*cappedGradientBase 1 τ a) ≤ 1 := by
  have hb := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  have hden : 0 < (τ+‖a‖^2)^2*cappedGradientBase 1 τ a := by positivity
  refine ⟨by positivity,?_⟩
  by_cases hq : ‖a‖^2=0
  · simp only [hq,mul_zero,zero_div];norm_num
  · have hpos : 0 < ‖a‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
    have hh := (capped_longitudinal_bounds 1 τ (by norm_num) hτ a a).2
    rw [real_inner_self_eq_norm_sq] at hh
    have hp := (div_le_iff₀ hden).mp hh
    have hpoly : τ^2*‖a‖^2 ≤ (τ+‖a‖^2)^2*cappedGradientBase 1 τ a := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      convert! hp using 1 <;> ring
    exact (div_le_one hden).mpr hpoly

 theorem nativeExteriorPowerRank_norm_sq_bound {n : ℕ}
    (D : ℝ) (hD : 0 < D)
    (hd : ∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ D)
    (A r τ : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hτ : 0 < τ)
    (a : EuclideanSpace ℝ (Fin n)) :
    nativeExteriorPowerRank A r τ a*‖a‖^2 ≤
      (r+2*D*(A+1))*cappedGradientBase 1 τ a ^ (r/2) := by
  let Q := ‖a‖^2
  let Z := τ^2*‖a‖^2/((τ+‖a‖^2)^2*cappedGradientBase 1 τ a)
  let w := cappedGradientBase 1 τ a ^ (r/2)
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hz : 0 ≤ Z ∧ Z ≤ 1 := capped_power_radial_ratio_bounds τ hτ a
  have hgZ : nativeExteriorGate A a*Z ≤ 1 := by
    have hh := mul_le_mul (nativeExteriorGate_le_one A a) hz.2 hz.1 (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using hh
  have hmain : nativeExteriorGate A a*r*Z ≤ r := by
    have hh := mul_le_mul_of_nonneg_left hgZ hr
    convert! hh using 1 <;> ring
  have hslope : deriv Real.smoothTransition (Q-A)*Q ≤ D*(A+1) := by
    by_cases hQ : Q ≤ A+1
    · exact mul_le_mul (hd (Q-A)).2 hQ (sq_nonneg _) hD.le
    · have hzero : deriv Real.smoothTransition (Q-A)=0 :=
        smoothTransition_deriv_zero_outside (Or.inr (by linarith))
      rw [hzero,zero_mul]
      positivity
  have hsum := add_le_add hmain (mul_le_mul_of_nonneg_left hslope (by norm_num : (0 : ℝ) ≤ 2))
  have he : nativeExteriorPowerRank A r τ a*‖a‖^2=
      (nativeExteriorGate A a*r*Z+2*deriv Real.smoothTransition (Q-A)*Q)*w := by
    dsimp only [nativeExteriorPowerRank,Q,Z,w]
    ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_right hsum hw
  convert! hm using 1 <;> ring

 theorem exists_exterior_capped_load_weight_budget :
    ∃ D : ℝ,0 < D ∧ ∀ {n : ℕ} (A r τ : ℝ),0 ≤ A → 0 ≤ r → 0 < τ →
      ∀ a : EuclideanSpace ℝ (Fin n),
        nativeExteriorPowerWeight A r τ a+
            nativeExteriorPowerRank A r τ a*(n : ℝ)^2*‖a‖^2 ≤
          (1+(n : ℝ)^2*(r+2*D*(A+1)))*cappedGradientBase 1 τ a ^ (r/2) := by
  obtain ⟨D,hD,hd⟩ := exists_smoothTransition_deriv_global_bound
  refine ⟨D,hD,?_⟩
  intro n A r τ hA hr hτ a
  have hw := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) (r/2)).le
  have hα : nativeExteriorPowerWeight A r τ a ≤ cappedGradientBase 1 τ a ^ (r/2) := by
    have hh := mul_le_mul_of_nonneg_right (nativeExteriorGate_le_one A a) hw
    simpa only [nativeExteriorPowerWeight,one_mul] using hh
  have hβ := mul_le_mul_of_nonneg_left
    (nativeExteriorPowerRank_norm_sq_bound D hD hd A r τ hA hr hτ a) (sq_nonneg (n : ℝ))
  have hh := add_le_add hα hβ
  convert! hh using 1 <;> ring

end WeightedCalderon.Extension
