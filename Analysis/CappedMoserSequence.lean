module

public import CappedSourceIterationStep
public import CappedUniformMinimizerEnergy
public import GradientMoserCutoffs
public import GradientMoserCoefficients
public import GradientMoserEnergyRecurrence

/-!
# The actual weighted capped PDE generates a genuine Moser energy recurrence

Every power moment, compact cutoff and integral is actual. The scalar
recurrence constants are selected before original epsilon/L and before the
weak H1 unknown. No Moser recurrence, gradient bound, H2 graph, chain-test
admissibility or elliptic estimate is supplied as a theorem hypothesis.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def gradientMoserLocalEnergy {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (z : EuclideanSpace ℝ (Fin n)) (R p ε L χ : ℝ) (W : WkpSpaceOn n 2 2 V) (j : ℕ) : ℝ :=
  (domainMeasure n V).real univ + 1 +
    ∫ x in ball z (gradientMoserRadius R j), normalizedCappedPowerSize p ε L (gradientMoserPower p χ j)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V

theorem exists_actual_capped_moser_recurrence {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) (hRV : closedBall z R ⊆ V) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) →
      ∃ (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V),
        lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
        ((wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => ⟪cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ) ∧
        (∀ j, Integrable (fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p (q.toReal / 2) j)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))
            ((domainMeasure n V).restrict (ball z (gradientMoserRadius R j)))) ∧
        (∀ j, 1 ≤ gradientMoserLocalEnergy z R p ε L (q.toReal / 2) W j) ∧
        (∀ j, gradientMoserLocalEnergy z R p ε L (q.toReal / 2) W (j + 1) ≤
          (C * B ^ j * gradientMoserLocalEnergy z R p ε L (q.toReal / 2) W j) ^ (q.toReal / 2)) := by
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  have hqReal : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hqtop hq2
  let χ := q.toReal / 2
  have hχ : 1 < χ := by dsimp [χ]; linarith
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hβ := cappedIterationBaseExponent_pos p hp
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    change volume.restrict V univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top⟩
  obtain ⟨Cs, D1, D2, hCs, hD1, hD2, _, hfamily⟩ :=
    exists_actual_capped_local_moment_step hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc
  obtain ⟨D, hD, hcutoffs⟩ := exists_gradient_moser_cutoff_family n
  obtain ⟨η, hη⟩ := hcutoffs z R hR
  let μ0 := (domainMeasure n V).real univ
  have hμ0 : 0 ≤ μ0 := ENNReal.toReal_nonneg
  let K := cappedPowerGrowthConstant p χ * (2 : ℝ) ^ χ
  have hc := cappedIterationLowerConstant_pos p
  have hK : 0 ≤ K := by dsimp [K]; unfold cappedPowerGrowthConstant; positivity
  have hCdata := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  have hStep : 0 ≤ gradientMoserStepBound p D1 D2 := by unfold gradientMoserStepBound; positivity
  let Cbar := 1 + (n : ℝ) * Cs ^ 2 * gradientMoserStepBound p D1 D2 * (1 + (4 * D / R) ^ 2)
  let B := 4 * χ ^ 2
  let C := (2 + 2 * K) * Cbar
  have hCbar : 1 ≤ Cbar := by
    have hh : 0 ≤ (n : ℝ) * Cs ^ 2 * gradientMoserStepBound p D1 D2 * (1 + (4 * D / R) ^ 2) := by positivity
    exact le_add_of_nonneg_right hh
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg χ]
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [hCbar, hK, mul_nonneg hK (zero_le_one.trans hCbar)]
  refine ⟨C, B, hC, hB, ?_⟩
  intro ε hε hε1 L hL U hweak
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨W, F, hW, hF, hstep⟩ := hfamily ε hε hε1 L hL U hweak
  let Q := fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let I := fun j => ∫ x in ball z (gradientMoserRadius R j),
    normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x) ∂domainMeasure n V
  let E := gradientMoserLocalEnergy z R p ε L χ W
  let G := fun j => (D / R) * (2 : ℝ) ^ (j + 2)
  let A := fun j => (n : ℝ) * Cs ^ 2 * cappedSobolevStepFactor p (gradientMoserPower p χ j) D1 D2 * (1 + (G j) ^ 2)
  have hG (j) : 0 ≤ G j := by dsimp [G]; positivity
  have hSV (j) : ball z (gradientMoserRadius R j) ⊆ V :=
    (ball_subset_ball (gradientMoserRadius_le R hR j)).trans (ball_subset_closedBall.trans hRV)
  have hpower (j) : nextCappedTestPower p χ (gradientMoserPower p χ j) = gradientMoserPower p χ (j + 1) := by
    rw [nextCappedTestPower, ← gradientMoserPower_succ]
  have hηone (j) : ∀ x ∈ ball z (gradientMoserRadius R (j + 1)), (η j).toFun x = 1 :=
    fun x hx => (hη j).2.1 x (ball_subset_closedBall hx)
  have hMom : ∀ j, Integrable (fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x))
      ((domainMeasure n V).restrict (ball z (gradientMoserRadius R j))) := by
    intro j
    induction j with
    | zero =>
      have hi := nativeCappedRelativeSize_integrable p ε L hp hε hLp (lowerOrderCLM (by omega : 1 ≤ 2) W)
      have hi' : Integrable (fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p χ 0) (Q x)) (domainMeasure n V) := by
        simpa only [gradientMoserPower, pow_zero, sub_self, mul_zero, normalizedCappedPowerSize,
          zero_div, Real.rpow_zero, mul_one, Q, nativeCappedRelativeSize] using! hi
      exact hi'.restrict
    | succ j ih =>
      obtain ⟨hnext, _⟩ := hstep (gradientMoserPower p χ j) (gradientMoserPower_nonneg p χ hp hχ.le j)
        (ball z (gradientMoserRadius R j)) (ball z (gradientMoserRadius R (j + 1)))
        isOpen_ball.measurableSet isOpen_ball.measurableSet (hSV j) (η j)
        (hη j).1 (hηone j) (hη j).2.2.1 (G j) (hG j) (hη j).2.2.2 ih
      rw [hpower j] at hnext
      have hh := hnext.sub (integrable_const (1 : ℝ))
      convert! hh using 1
      funext x
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
  have hI0 (j) : 0 ≤ I j := integral_nonneg fun x => normalizedCappedPowerSize_nonneg p ε L _ hε hLp _
  have hEbase (j) : μ0 + 1 ≤ E j := by
    change μ0 + 1 ≤ μ0 + 1 + I j
    exact le_add_of_nonneg_right (hI0 j)
  have hE1 (j) : 1 ≤ E j := (show 1 ≤ μ0 + 1 by linarith).trans (hEbase j)
  have hIE (j) : I j ≤ E j := by
    change I j ≤ μ0 + 1 + I j
    linarith only [hμ0]
  have hA0 (j) : 0 ≤ A j := by
    have hmain : 0 ≤ cappedSobolevStepFactor p (gradientMoserPower p χ j) D1 D2 := by unfold cappedSobolevStepFactor; positivity
    dsimp [A]
    positivity
  have hAgeom (j) : A j ≤ Cbar * B ^ j := by
    have hh := actual_moser_coefficient_geometric_bound p χ D1 D2 ((n : ℝ) * Cs ^ 2) D R hp hχ.le hD2 (by positivity) j
    have hbar : (n : ℝ) * Cs ^ 2 * gradientMoserStepBound p D1 D2 * (1 + (4 * D / R) ^ 2) ≤ Cbar := by dsimp [Cbar]; linarith
    exact hh.trans (mul_le_mul_of_nonneg_right hbar (pow_nonneg (by positivity : 0 ≤ 4 * χ ^ 2) j))
  have hrec (j) : E (j + 1) ≤ (C * B ^ j * E j) ^ χ := by
    obtain ⟨hnext, hbound⟩ := hstep (gradientMoserPower p χ j) (gradientMoserPower_nonneg p χ hp hχ.le j)
      (ball z (gradientMoserRadius R j)) (ball z (gradientMoserRadius R (j + 1)))
      isOpen_ball.measurableSet isOpen_ball.measurableSet (hSV j) (η j)
      (hη j).1 (hηone j) (hη j).2.2.1 (G j) (hG j) (hη j).2.2.2 (hMom j)
    rw [hpower j] at hnext hbound
    have hlow : I (j + 1) ≤ ∫ x in ball z (gradientMoserRadius R (j + 1)),
        1 + normalizedCappedPowerSize p ε L (gradientMoserPower p χ (j + 1)) (Q x) ∂domainMeasure n V := by
      apply integral_mono_ae (hMom (j + 1)) hnext
      exact Eventually.of_forall fun x => by linarith
    have hμT : ((domainMeasure n V).restrict (ball z (gradientMoserRadius R (j + 1)))).real univ ≤ μ0 := by
      simp only [measureReal_def, Measure.restrict_apply_univ]
      exact ENNReal.toReal_mono (measure_ne_top (domainMeasure n V) univ) (measure_mono (subset_univ _))
    have hnew : E (j + 1) ≤ μ0 + 1 + K * (μ0 + (A j * I j) ^ χ) := by
      have hh := hlow.trans hbound
      have hm' := mul_le_mul_of_nonneg_left (add_le_add hμT (le_rfl : (A j * I j) ^ χ ≤ (A j * I j) ^ χ)) hK
      change I (j + 1) ≤ K * (((domainMeasure n V).restrict (ball z (gradientMoserRadius R (j + 1)))).real univ + (A j * I j) ^ χ) at hh
      change μ0 + 1 + I (j + 1) ≤ μ0 + 1 + K * (μ0 + (A j * I j) ^ χ)
      exact add_le_add le_rfl (hh.trans hm')
    exact energy_to_moser_recurrence μ0 K Cbar B χ (E j) (E (j + 1)) (I j) (A j) j
      hμ0 hK hCbar hB hχ.le (hEbase j) (hI0 j) (hIE j) (hA0 j) (hAgeom j) hnew
  exact ⟨W, F, hW, hF, hMom, hE1, hrec⟩


end WeightedCalderon.CriticalRegularity
