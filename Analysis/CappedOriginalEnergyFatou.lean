module

public import CappedHalfPowerLimit
public import CappedUniformMinimizerEnergy
public import NonnegativeIntegralFatou

/-!
# Actual original Lp gradient-energy upgrade by capped-density Fatou

The literal capped relative energy tends to |a|^p even at zero vectors.
Therefore an actual a.e. gradient limit inherits genuine global Lp
membership and the original p-energy budget from actual integrable capped
H1 gradients. This conditional limit lemma does not supply the global a.e.
limit or original trace identification. Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cappedHalfPower_norm_sq (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖cappedHalfPower p ε L a‖ ^ 2 = cappedGradientBase ε L a ^ ((p - 2) / 2) * ‖a‖ ^ 2 := by
  rw [cappedHalfPower_norm p ε L hε hL, mul_pow]
  have he : (cappedGradientBase ε L a ^ ((p - 2) / 4)) ^ 2 =
      cappedGradientBase ε L a ^ ((p - 2) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (cappedGradientBase_pos ε L hε hL a).le]
    congr 1
    ring
  rw [he]

theorem capped_relative_size_tendsto {α : Type*} {l : Filter α}
    (p : ℝ) (hp : 1 < p) (ε L : α → ℝ) (a : α → E) (v : E)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε l (𝓝 0)) (hL : Tendsto L l atTop) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun j => cappedGradientBase (ε j) (L j) (a j) ^ ((p - 2) / 2) * ‖a j‖ ^ 2)
      l (𝓝 (‖v‖ ^ p)) := by
  have hh := (cappedHalfPower_tendsto p hp ε L a v hεpos hε1 hLone hε hL ha).norm.pow 2
  have htarget : ‖radialPowerMap (p / 2) v‖ ^ 2 = ‖v‖ ^ p := by
    rw [radialPowerMap_norm (p / 2) (by linarith), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg v)]
    congr 1
    ring
  simpa only [cappedHalfPower_norm_sq p _ _ (hεpos _) (lt_of_lt_of_le zero_lt_one (hLone _)), htarget] using! hh

theorem native_capped_gradient_limit_original_energy_fatou {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (hp : 1 < p) (ε L : ℕ → ℝ)
    (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n Ω))
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (hbudget : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0)
    (halim : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (a x))) :
    MemLp a (ENNReal.ofReal p) (domainMeasure n Ω) ∧
      Integrable (fun x => ‖a x‖ ^ p) (domainMeasure n Ω) ∧
      (∫ x, ‖a x‖ ^ p ∂domainMeasure n Ω) ≤ E0 := by
  have hpos j : ∀ᵐ x ∂domainMeasure n Ω, 0 ≤ nativeCappedRelativeSize p (ε j) (L j) (U j) x :=
    Eventually.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (cappedGradientBase_pos (ε j) (L j) (hε j) (lt_of_lt_of_le zero_lt_one (hL j)) _).le _)
      (sq_nonneg _)
  have hlim : ∀ᵐ x ∂domainMeasure n Ω, Tendsto (fun j => nativeCappedRelativeSize p (ε j) (L j) (U j) x)
      atTop (𝓝 (‖a x‖ ^ p)) := by
    filter_upwards [halim] with x hx
    exact capped_relative_size_tendsto p hp ε L (fun j => wkpGradientCLM (U j) x) (a x)
      hε hε1 hL hεlim hLlim hx
  obtain ⟨hi, hI⟩ := integrable_and_integral_budget_of_nonneg_ae_tendsto (domainMeasure n Ω)
    (fun j => nativeCappedRelativeSize p (ε j) (L j) (U j)) (fun x => ‖a x‖ ^ p)
    (fun j => nativeCappedRelativeSize_integrable p (ε j) (L j) hp (hε j)
      (lt_of_lt_of_le zero_lt_one (hL j)) (U j)) hpos
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _) E0 hE0 hbudget hlim
  have hm : MemLp a (ENNReal.ofReal p) (domainMeasure n Ω) := by
    apply (integrable_norm_rpow_iff ha (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using hi
  exact ⟨hm, hi, hI⟩


end WeightedCalderon.CriticalRegularity
