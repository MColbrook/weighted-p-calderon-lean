module

public import CappedMoserBound
public import CappedMoserInitialEnergy
public import GradientMoserExponent

/-!
# Uniform actual interior gradient cap from original-domain relative energy

A finite Sobolev gain exponent is constructed in every positive dimension.
The full actual weak-PDE iteration is applied, its initial energy is proved
bounded by the original-domain integral, and true gradient restriction
identifies the literal original H1 gradient. One constant is chosen before
all original regularizations, unknowns and integral budget values.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_uniform_capped_weak_gradient_bound_of_energy {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) (hRV : closedBall z R ⊆ V) :
    ∃ D : ℝ, 0 < D ∧ ∀ E0 : ℝ, 0 ≤ E0 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) →
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∀ᵐ x ∂volume.restrict (ball z (R / 2)),
        ‖wkpGradientCLM U x‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) *
          (D * ((domainMeasure n V).real univ + 1 + E0)) ^ ((2 * cappedIterationBaseExponent p)⁻¹) := by
  obtain ⟨q, hq2, hq⟩ := exists_gradient_moser_sobolev_exponent n hn
  obtain ⟨D, hD, hfamily⟩ := exists_actual_capped_interior_gradient_bound
    hn hΩ hΩb hV hVc hVΩ hq2 hq p hp b hb hbc z R hR hRV
  have hβ := cappedIterationBaseExponent_pos p hp
  have hSV : ball z (R / 2) ⊆ V :=
    (ball_subset_ball (by linarith : R / 2 ≤ R)).trans (ball_subset_closedBall.trans hRV)
  have hmeasure : (domainMeasure n V).restrict (ball z (R / 2)) = volume.restrict (ball z (R / 2)) := by
    rw [domainMeasure, Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hSV]
  refine ⟨D, hD, ?_⟩
  intro E0 hE0 ε hε hε1 L hL U hweak henergy
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨W, F, hW, _, hbound⟩ := hfamily ε hε hε1 L hL U hweak
  have hinit := (gradientMoserLocalEnergy_zero_le_original hV.measurableSet
    (subset_closure.trans hVΩ) p ε L (q.toReal / 2) hp hε hLp U W hW z R).trans
      (add_le_add (le_rfl : (domainMeasure n V).real univ + 1 ≤ (domainMeasure n V).real univ + 1) henergy)
  have hinit0 : 0 ≤ gradientMoserLocalEnergy z R p ε L (q.toReal / 2) W 0 := by
    have hi0 : 0 ≤ ∫ x in ball z (gradientMoserRadius R 0), normalizedCappedPowerSize p ε L (gradientMoserPower p (q.toReal / 2) 0)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V :=
      integral_nonneg fun x => normalizedCappedPowerSize_nonneg p ε L _ hε hLp _
    unfold gradientMoserLocalEnergy
    exact add_nonneg (add_nonneg ENNReal.toReal_nonneg (by norm_num)) hi0
  have hpow := Real.rpow_le_rpow (mul_nonneg hD.le hinit0)
    (mul_le_mul_of_nonneg_left hinit hD.le) (inv_nonneg.mpr (by positivity : 0 ≤ 2 * cappedIterationBaseExponent p))
  have hcap := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ))
  have hgrad := ae_mono (μ := (domainMeasure n V).restrict (ball z (R / 2))) Measure.restrict_le_self
    (capped_h2_gradient_restrict_ae hV.measurableSet (subset_closure.trans hVΩ) U W hW)
  have hb' : ∀ᵐ x ∂(domainMeasure n V).restrict (ball z (R / 2)),
      ‖wkpGradientCLM U x‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) *
        (D * ((domainMeasure n V).real univ + 1 + E0)) ^ ((2 * cappedIterationBaseExponent p)⁻¹) := by
    filter_upwards [hbound, hgrad] with x hx hgradx
    rw [← hgradx]
    exact hx.trans hcap
  rwa [hmeasure] at hb'


end WeightedCalderon.CriticalRegularity
