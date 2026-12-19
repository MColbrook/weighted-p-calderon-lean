module
public import ExteriorNormalizedPower
public import CappedMomentRecurrence

/-! True all-p high/low growth for the actual exterior-gated relative size.
Normalization B=A+2 keeps the ENTIRE transition region bounded by one,
independently of the test power. Above that region the actual gate is one
and the proved constitutive lower power gives the exact next exponent.
Every constant is independent of both original caps and the test power.
No unknown-gradient range, desired recurrence or closure regularity input.
Reuse Analytic AI's proved all-p constitutive comparison and real growth
algebra, Mathlib actual Bochner domination; new gated assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 def exteriorPowerGrowthConstant (A p χ : ℝ) : ℝ :=
    (A+2)^max 1 (p/2)+1+cappedIterationLowerConstant p^(1-χ)

 theorem exterior_normalized_power_growth {n : ℕ} (A p ε L χ r : ℝ)
    (hA : 0 ≤ A) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hχ : 1 ≤ χ) (hr : 0 ≤ r) (a : Space n) :
    1+exteriorNormalizedPowerSize (A+2) p ε L (nextCappedTestPower p χ r) a ≤
      exteriorPowerGrowthConstant A p χ *
        (1+((nativeExteriorGate A a)^2*exteriorNormalizedPowerSize (A+2) p ε L r a)^χ) := by
  have hB : 0 < A+2 := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hc := cappedIterationLowerConstant_pos p
  have hβ := cappedIterationBaseExponent_pos p hp
  have hs := exteriorNormalizedPowerSize_nonneg (A+2) p ε L r hB hε hLp a
  have hM : 0 ≤ ((nativeExteriorGate A a)^2*exteriorNormalizedPowerSize (A+2) p ε L r a)^χ :=
    Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hs) _
  have hbase : 0 ≤ (A+2)^max 1 (p/2) := Real.rpow_nonneg hB.le _
  have hcp : 0 ≤ cappedIterationLowerConstant p^(1-χ) := Real.rpow_nonneg hc.le _
  have hC1 : 1 ≤ exteriorPowerGrowthConstant A p χ := by
    unfold exteriorPowerGrowthConstant
    linarith
  have hCc : cappedIterationLowerConstant p^(1-χ) ≤ exteriorPowerGrowthConstant A p χ := by
    unfold exteriorPowerGrowthConstant
    linarith
  by_cases ha : A+1 ≤ ‖a‖^2
  · have hg : nativeExteriorGate A a=1 := by
      apply Real.smoothTransition.one_of_one_le
      linarith
    have hσ : 0 < (1+‖a‖^2)/(A+2) := by positivity
    have hσle : (1+‖a‖^2)/(A+2) ≤ (1+‖a‖^2)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hpw := Real.rpow_le_rpow hσ.le hσle hβ.le
    have hlower := (mul_le_mul_of_nonneg_left hpw hc.le).trans
      (capped_relative_size_high_lower p ε L hp hε hε1 hL a (by linarith))
    have hY : 0 < cappedGradientBase ε L a^((p-2)/2)*‖a‖^2 :=
      mul_pos (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp a) _)
        (by linarith)
    have hh := weighted_power_growth_algebra _ ((1+‖a‖^2)/(A+2))
      (cappedIterationLowerConstant p) (cappedIterationBaseExponent p) χ r
        hY hσ hc hχ hlower
    change exteriorNormalizedPowerSize (A+2) p ε L (nextCappedTestPower p χ r) a ≤
      cappedIterationLowerConstant p^(1-χ)*exteriorNormalizedPowerSize (A+2) p ε L r a^χ at hh
    rw [hg]
    simp only [one_pow,one_mul]
    calc
      _ ≤ 1+cappedIterationLowerConstant p^(1-χ)*exteriorNormalizedPowerSize (A+2) p ε L r a^χ :=
        add_le_add le_rfl hh
      _ ≤ exteriorPowerGrowthConstant A p χ+
          exteriorPowerGrowthConstant A p χ*exteriorNormalizedPowerSize (A+2) p ε L r a^χ :=
        add_le_add hC1 (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg hs _))
      _ = _ := by ring
  · have ha' : ‖a‖^2 ≤ A+1 := le_of_not_ge ha
    have hn := nextCappedTestPower_nonneg p χ r hp hχ hr
    have hpw : ((1+‖a‖^2)/(A+2))^(nextCappedTestPower p χ r/2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hB).2 (by linarith)) (by linarith)
    have hY0 : 0 ≤ cappedGradientBase ε L a^((p-2)/2)*‖a‖^2 :=
      mul_nonneg (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hLp a).le _) (sq_nonneg _)
    have hY := (capped_relative_size_uniform_upper p ε L hp hε hε1 hL a).trans
      (Real.rpow_le_rpow (by positivity) (by linarith : 1+‖a‖^2 ≤ A+2)
        (zero_le_one.trans (le_max_left (1 : ℝ) (p/2))))
    have hh := (mul_le_mul_of_nonneg_left hpw hY0).trans ((mul_one _).le.trans hY)
    change exteriorNormalizedPowerSize (A+2) p ε L (nextCappedTestPower p χ r) a ≤
      (A+2)^max 1 (p/2) at hh
    have hl : 1+(A+2)^max 1 (p/2) ≤ exteriorPowerGrowthConstant A p χ := by
      unfold exteriorPowerGrowthConstant
      linarith
    calc
      _ ≤ 1+(A+2)^max 1 (p/2) := add_le_add le_rfl hh
      _ ≤ exteriorPowerGrowthConstant A p χ := hl
      _ ≤ _ := by nlinarith only [mul_nonneg (zero_le_one.trans hC1) hM]

 theorem exterior_normalized_next_integral_bound {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (A p ε L χ r : ℝ)
    (hA : 0 ≤ A) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hχ : 1 ≤ χ) (hr : 0 ≤ r) {G : α → Space n} (hG : AEStronglyMeasurable G μ)
    (hmoment : Integrable (fun x => ((nativeExteriorGate A (G x))^2*
      exteriorNormalizedPowerSize (A+2) p ε L r (G x))^χ) μ) :
    Integrable (fun x => 1+exteriorNormalizedPowerSize (A+2) p ε L
      (nextCappedTestPower p χ r) (G x)) μ ∧
    (∫ x,1+exteriorNormalizedPowerSize (A+2) p ε L (nextCappedTestPower p χ r) (G x) ∂μ) ≤
      exteriorPowerGrowthConstant A p χ *
        (μ.real univ+∫ x,((nativeExteriorGate A (G x))^2*
          exteriorNormalizedPowerSize (A+2) p ε L r (G x))^χ ∂μ) := by
  have hB : 0 < A+2 := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hmain (x : α) := exterior_normalized_power_growth A p ε L χ r hA hp hε hε1 hL hχ hr (G x)
  have hi := ((integrable_const (1 : ℝ)).add hmoment).const_mul (exteriorPowerGrowthConstant A p χ)
  have hmeas := (aestronglyMeasurable_const (b := (1 : ℝ))).add
    (exteriorNormalizedPowerSize_aestronglyMeasurable (A+2) p ε L
      (nextCappedTestPower p χ r) hB hε hLp hG)
  have hactual : Integrable (fun x => 1+exteriorNormalizedPowerSize (A+2) p ε L
      (nextCappedTestPower p χ r) (G x)) μ := by
    apply hi.mono' hmeas
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (by
        have hs := exteriorNormalizedPowerSize_nonneg (A+2) p ε L
          (nextCappedTestPower p χ r) hB hε hLp (G x)
        linarith)]
      exact hmain x
  refine ⟨hactual,?_⟩
  have hh := integral_mono_ae hactual hi (Eventually.of_forall hmain)
  exact hh.trans_eq (by
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hmoment,integral_const]
    simp only [smul_eq_mul,mul_one])

end WeightedCalderon.Extension
