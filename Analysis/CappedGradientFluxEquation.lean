module

public import CappedFluxDominatedLimit
public import CappedCompactWeakPair
public import CappedHalfPowerUniformBudget

/-!
# The actual limiting gradient satisfies the original weighted flux equation

The weak capped PDE gives the literal compact-test identities internally.
The true gradient subsequence, its uniform cap and the joint cap-removal
formula give dominated convergence. The limiting integral is separately
proved integrable; a total nonintegrable integral cannot make the equation
vacuous. This theorem concerns an actual limiting gradient field; the scalar
potential and original trace identification are separate work.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem original_flux_pair_integrable_of_bounds
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (γ : α → ℝ) (a w : α → EuclideanSpace ℝ (Fin n))
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ) (hw : AEStronglyMeasurable w μ)
    (Γ N T : ℝ) (hΓ : 0 ≤ Γ) (hN : 0 ≤ N)
    (hγbound : ∀ᵐ x ∂μ, |γ x| ≤ Γ) (habound : ∀ᵐ x ∂μ, ‖a x‖ ≤ N)
    (hwbound : ∀ᵐ x ∂μ, ‖w x‖ ≤ T) :
    Integrable (fun x => ⟪(γ x * ‖a x‖ ^ (p - 2)) • a x, w x⟫_ℝ) μ := by
  have he : p - 1 - 1 = p - 2 := by ring
  have hm : AEStronglyMeasurable (fun x => ⟪γ x • radialPowerMap (p - 1) (a x), w x⟫_ℝ) μ := (hγ.smul ((radialPowerMap_continuous (p - 1) (by linarith)).comp_aestronglyMeasurable ha)).inner hw
  have heq : (fun x => ⟪γ x • radialPowerMap (p - 1) (a x), w x⟫_ℝ) =
      (fun x => ⟪(γ x * ‖a x‖ ^ (p - 2)) • a x, w x⟫_ℝ) := by
    funext x
    simp only [radialPowerMap, he, smul_smul]
  rw [heq] at hm
  apply (integrable_const (Γ * N ^ (p - 1) * T)).mono' hm
  filter_upwards [hγbound, habound, hwbound] with x hγx hax hwx
  have hflux : ‖(γ x * ‖a x‖ ^ (p - 2)) • a x‖ ≤ Γ * N ^ (p - 1) := by
    have heq' : (γ x * ‖a x‖ ^ (p - 2)) • a x = γ x • radialPowerMap (p - 1) (a x) := by
      simp only [radialPowerMap, he, smul_smul]
    rw [heq', norm_smul, Real.norm_eq_abs, radialPowerMap_norm (p - 1) (by linarith)]
    exact mul_le_mul hγx (Real.rpow_le_rpow (norm_nonneg _) hax (by linarith))
      (Real.rpow_nonneg (norm_nonneg _) _) hΓ
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hflux hwx (norm_nonneg _) (mul_nonneg hΓ (Real.rpow_nonneg hN _)))

theorem native_capped_gradient_limit_original_flux_equation {n : ℕ}
    {Ω B : Set (EuclideanSpace ℝ (Fin n))} (hBΩ : B ⊆ Ω)
    (hBb : Bornology.IsBounded B)
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : AEStronglyMeasurable γ (domainMeasure n Ω))
    (Γ : ℝ) (hΓ : 0 ≤ Γ) (hγbound : ∀ᵐ x ∂domainMeasure n Ω, |γ x| ≤ Γ)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) v) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p γ (ε j) (L j) (U j) v x ∂domainMeasure n Ω) = 0)
    (N : ℝ) (hN : 0 ≤ N)
    (hcap : ∀ j, ∀ᵐ x ∂domainMeasure n B, ‖wkpGradientCLM (U j) x‖ ≤ N)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n B))
    (habound : ∀ᵐ x ∂domainMeasure n B, ‖a x‖ ≤ N)
    (halim : ∀ᵐ x ∂domainMeasure n B, Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (a x))) :
    ∀ ψ : TestFunctionOn n B,
      Integrable (fun x => ⟪(γ x * ‖a x‖ ^ (p - 2)) • a x, gradient ψ.1.toFun x⟫_ℝ) (domainMeasure n B) ∧
      (∫ x, ⟪(γ x * ‖a x‖ ^ (p - 2)) • a x, gradient ψ.1.toFun x⟫_ℝ ∂domainMeasure n B) = 0 := by
  intro ψ
  letI : IsFiniteMeasure (domainMeasure n B) := ⟨by
    simpa only [domainMeasure, Measure.restrict_apply_univ] using hBb.measure_lt_top (μ := volume)⟩
  have hγB := hγ.mono_measure (domainMeasure_le hBΩ)
  have hγboundB := ae_mono (domainMeasure_le hBΩ) hγbound
  obtain ⟨_, T, _, hT, hboundψ⟩ := smooth_compact_scalar_and_gradient_bounds
    ψ.1.toFun ψ.1.contDiff ψ.1.hasCompactSupport
  have hw : AEStronglyMeasurable (gradient ψ.1.toFun) (domainMeasure n B) :=
    (PDE.Analysis.contDiff_top_gradient ψ.1.contDiff).continuous.aestronglyMeasurable
  have hwbound : ∀ᵐ x ∂domainMeasure n B, ‖gradient ψ.1.toFun x‖ ≤ T :=
    Eventually.of_forall fun x => (hboundψ x).2
  have hi := original_flux_pair_integrable_of_bounds (domainMeasure n B) p hp γ a
    (gradient ψ.1.toFun) hγB ha hw Γ N T hΓ hN hγboundB habound hwbound
  have hlim := tendsto_integral_capped_flux_pair (domainMeasure n B) p hp γ hγB ε L
    (fun j x => wkpGradientCLM (U j) x) a (gradient ψ.1.toFun)
    (fun j => (Lp.memLp (wkpGradientCLM (U j))).aestronglyMeasurable.mono_measure (domainMeasure_le hBΩ))
    hw hε hε1 hL hεlim hLlim Γ N T hΓ hN hT hγboundB hcap hwbound halim
  have hzero j := (native_capped_compact_weak_pair hBΩ p γ (ε j) (L j) (U j) (hweak j) ψ).2
  have hlim0 : Tendsto (fun j => ∫ x,
      ⟪cappedRegularizedFlux p (γ x) (ε j) (L j) (wkpGradientCLM (U j) x), gradient ψ.1.toFun x⟫_ℝ
      ∂domainMeasure n B) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using tendsto_const_nhds (x := (0 : ℝ))
  exact ⟨hi, tendsto_nhds_unique hlim hlim0⟩


end WeightedCalderon.CriticalRegularity
