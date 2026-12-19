module

public import CappedMoserSequence
public import PDE.CalculusOfVariations.LocalMinimizer.Dirichlet

/-!
# The actual local Moser initial energy is bounded by the original H1 energy

The true weak-gradient restriction identity identifies relative sizes almost
everywhere. Genuine nonnegative integral monotonicity on the nested measures
then bounds the literal initial Moser energy by the original-domain relative
energy. No budget or representative identity is assumed beyond the actual
proved H2-to-H1 restriction.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem capped_h2_gradient_restrict_ae {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV hVΩ U) :
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
        wkpGradientCLM U := by
  rw [hW]
  exact wkpGradientCLM_restrictCLM_ae hV hVΩ U

theorem gradientMoserLocalEnergy_zero_le_original {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (p ε L χ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV hVΩ U)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    gradientMoserLocalEnergy z R p ε L χ W 0 ≤
      (domainMeasure n V).real univ + 1 + (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) := by
  have hgrad := capped_h2_gradient_restrict_ae hV hVΩ U W hW
  have hiW := nativeCappedRelativeSize_integrable p ε L hp hε hL (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hiU := nativeCappedRelativeSize_integrable p ε L hp hε hL U
  have hnonW : 0 ≤ᵐ[domainMeasure n V] nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) :=
    Eventually.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL _).le _) (sq_nonneg _)
  have hnonU : 0 ≤ᵐ[domainMeasure n Ω] nativeCappedRelativeSize p ε L U :=
    Eventually.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL _).le _) (sq_nonneg _)
  have hlocal := integral_mono_measure (μ := (domainMeasure n V).restrict (ball z R)) Measure.restrict_le_self hnonW hiW
  have heq : (∫ x, nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) x ∂domainMeasure n V) =
      ∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n V := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    unfold nativeCappedRelativeSize
    rw [hx]
  rw [heq] at hlocal
  have hwhole := integral_mono_measure (domainMeasure_le hVΩ) hnonU hiU
  have htotal := hlocal.trans hwhole
  unfold gradientMoserLocalEnergy
  simpa only [gradientMoserRadius, Nat.zero_add, pow_one, gradientMoserPower, pow_zero,
    sub_self, mul_zero, normalizedCappedPowerSize, zero_div, Real.rpow_zero, mul_one,
    nativeCappedRelativeSize, show R / 2 + R / (2 : ℝ) = R by ring] using!
      add_le_add (le_rfl : (domainMeasure n V).real univ + 1 ≤ (domainMeasure n V).real univ + 1) htotal


end WeightedCalderon.CriticalRegularity
