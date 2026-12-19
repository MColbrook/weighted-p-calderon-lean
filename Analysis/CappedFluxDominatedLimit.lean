module

public import CappedJointFluxLimit

/-!
# Literal integral flux-pair convergence with uniform interior gradient bounds

The domination budget is calculated from the actual capped flux. Both
regularizations disappear in the pointwise theorem, including at a zero
limiting gradient. The conclusion concerns the genuine weighted original
p-flux integral, not a supplied continuity functional.
Author: Codex AI; Mathlib dominated convergence.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tendsto_integral_capped_flux_pair
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ℝ) (hp : 1 < p) (γ : α → ℝ) (hγ : AEStronglyMeasurable γ μ)
    (ε L : ℕ → ℝ) (a : ℕ → α → E) (v w : α → E)
    (ha : ∀ j, AEStronglyMeasurable (a j) μ) (hw : AEStronglyMeasurable w μ)
    (hεpos : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hLone : ∀ j, 1 ≤ L j)
    (hε : Tendsto ε atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (Γ N T : ℝ) (hΓ : 0 ≤ Γ) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hγbound : ∀ᵐ x ∂μ, |γ x| ≤ Γ)
    (habound : ∀ j, ∀ᵐ x ∂μ, ‖a j x‖ ≤ N)
    (hwbound : ∀ᵐ x ∂μ, ‖w x‖ ≤ T)
    (halim : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => ∫ x, ⟪cappedRegularizedFlux p (γ x) (ε j) (L j) (a j x), w x⟫_ℝ ∂μ)
      atTop (𝓝 (∫ x, ⟪(γ x * ‖v x‖ ^ (p - 2)) • v x, w x⟫_ℝ ∂μ)) := by
  let B : ℝ := (1 + N ^ 2) ^ |(p - 2) / 2| * N ^ min 1 (p - 1)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hN _)
  have hm j : AEStronglyMeasurable (fun x =>
      ⟪cappedRegularizedFlux p (γ x) (ε j) (L j) (a j x), w x⟫_ℝ) μ := by
    have hc := (cappedRegularizedFlux_contDiff p 1 (ε j) (L j) (hεpos j)
      (lt_of_lt_of_le zero_lt_one (hLone j))).continuous.comp_aestronglyMeasurable (ha j)
    have heq : (fun x => cappedRegularizedFlux p (γ x) (ε j) (L j) (a j x)) =
        (fun x => γ x • cappedRegularizedFlux p 1 (ε j) (L j) (a j x)) := by
      funext x
      simp only [cappedRegularizedFlux, one_mul, smul_smul]
    have hflux : AEStronglyMeasurable (fun x => cappedRegularizedFlux p (γ x) (ε j) (L j) (a j x)) μ := by
      rw [heq]
      exact hγ.smul hc
    exact hflux.inner hw
  apply tendsto_integral_of_dominated_convergence (fun _ : α => Γ * B * T) hm (integrable_const _)
  · intro j
    filter_upwards [hγbound, habound j, hwbound] with x hγx hax hwx
    have hflux := (cappedRegularizedFlux_uniform_norm_bound p (γ x) (ε j) (L j) hp
      (hεpos j) (hε1 j) (hLone j) (a j x) N hN hax).trans
      (mul_le_mul_of_nonneg_right hγx hB)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hflux hwx (norm_nonneg _) (mul_nonneg hΓ hB))
  · filter_upwards [halim] with x hx
    exact (cappedRegularizedFlux_tendsto p hp (γ x) ε L (fun j => a j x) (v x)
      hεpos hε1 hLone hε hL hx).inner tendsto_const_nhds


end WeightedCalderon.CriticalRegularity
