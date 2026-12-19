module

public import CappedMoserSequence
public import GradientMoserEssentialBound
public import RealMoserIteration

/-!
# Actual capped weak-PDE essential interior gradient bound

The full true weighted energy sequence, every actual local moment and its
infinite recurrence are constructed from the source weak H1 equation.
The literal weak gradient has a genuine almost-everywhere bound on the
half ball. One outside constant is chosen before original epsilon/L and
unknowns; its remaining initial energy is the literal relative integral.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_actual_capped_interior_gradient_bound {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) (hRV : closedBall z R ⊆ V) :
    ∃ D : ℝ, 0 < D ∧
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
        (∀ᵐ x ∂(domainMeasure n V).restrict (ball z (R / 2)),
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤
            (2 : ℝ) ^ (1 / 2 : ℝ) *
              (D * gradientMoserLocalEnergy z R p ε L (q.toReal / 2) W 0) ^
                ((2 * cappedIterationBaseExponent p)⁻¹)) := by
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  have hqReal : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hqtop hq2
  let χ := q.toReal / 2
  have hχ : 1 < χ := by dsimp [χ]; linarith
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    change volume.restrict V univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top⟩
  obtain ⟨C, B, hC, hB, hfamily⟩ :=
    exists_actual_capped_moser_recurrence hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc z R hR hRV
  obtain ⟨D, hD, hroots⟩ := exists_uniform_moser_root_bound C B χ hC hB hχ
  refine ⟨D, hD, ?_⟩
  intro ε hε hε1 L hL U hweak
  obtain ⟨W, F, hW, hF, hmom, hE, hstep⟩ := hfamily ε hε hε1 L hL U hweak
  let E := gradientMoserLocalEnergy z R p ε L χ W
  let Q := fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  have hroot := hroots E hE hstep
  have hE0 : 0 < E 0 := zero_lt_one.trans_le (hE 0)
  have hA : 0 < D * E 0 := mul_pos hD hE0
  let μ := (domainMeasure n V).restrict (ball z (R / 2))
  have hsize (j) : Integrable (fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x)) μ := by
    exact (hmom j).mono_measure (Measure.restrict_mono_set (domainMeasure n V)
      (ball_subset_ball (gradientMoserRadius_half_le R hR j)))
  have hbudget (j) : (∫ x, normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x) ∂μ) ≤ E j := by
    have hnonneg : 0 ≤ᵐ[(domainMeasure n V).restrict (ball z (gradientMoserRadius R j))]
        fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x) :=
      Eventually.of_forall fun x => normalizedCappedPowerSize_nonneg p ε L _ hε
        (lt_of_lt_of_le (by norm_num) hL) _
    have hh := integral_mono_measure (Measure.restrict_mono_set (domainMeasure n V)
      (ball_subset_ball (gradientMoserRadius_half_le R hR j))) hnonneg (hmom j)
    have hμ0 : 0 ≤ (domainMeasure n V).real univ := ENNReal.toReal_nonneg
    refine hh.trans ?_
    change (∫ x in ball z (gradientMoserRadius R j), normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x) ∂domainMeasure n V) ≤
      (domainMeasure n V).real univ + 1 + (∫ x in ball z (gradientMoserRadius R j), normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (Q x) ∂domainMeasure n V)
    linarith
  have hbound := ae_gradient_bound_of_normalized_moser_energies (μ := μ) p ε L χ (D * E 0)
    hp hε hε1 hL hχ hA
    ((Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).restrict)
    E hE hroot hsize hbudget
  exact ⟨W, F, hW, hF, hbound⟩


end WeightedCalderon.CriticalRegularity
