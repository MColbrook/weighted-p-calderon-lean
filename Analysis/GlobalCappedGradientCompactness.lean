module

public import GlobalHalfPowerCompactness
public import GlobalCappedGradientBounds
public import CappedHalfPowerInverseLimit
public import CappedOriginalEnergyFatou

/-!
# Actual global a.e. gradient subsequence and original Lp energy

The constructed positive-mask Rellich graph gives one global half-power
subsequence. True weak-PDE Moser estimates give a finite sequence bound
at a.e. interior point. The proved reciprocal radial-power homeomorphism
therefore identifies the actual gradients globally. Literal capped-density
Fatou then constructs genuine original Lp gradient membership and energy.
No global scalar/trace identification or gradient continuity is assumed.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_global_capped_gradient_ae_subsequence_with_original_energy {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (ε L : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hL : ∀ j, 1 ≤ L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ → WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ j, ∀ T : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : ∀ j, (∫ x, nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) :
    ∃ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ AEStronglyMeasurable a (domainMeasure n Ω) ∧
      MemLp a (ENNReal.ofReal p) (domainMeasure n Ω) ∧
      Integrable (fun x => ‖a x‖ ^ p) (domainMeasure n Ω) ∧
      (∫ x, ‖a x‖ ^ p ∂domainMeasure n Ω) ≤ E0 ∧
      (∀ᵐ x ∂domainMeasure n Ω,
        Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (a x))) := by
  obtain ⟨v, φ, hφ, hv, hhalf⟩ := exists_global_halfpower_ae_subsequence hΩ hΩb hΩne p hp b hb hbc
    ε L hε (fun j => lt_of_lt_of_le zero_lt_one (hL j)) U hweak E0 hE0 henergy
  have hlocal := ae_exists_sequence_gradient_bound_from_capped_PDE hn hΩ hΩb hΩne p hp b hb hbc
    ε L hε hε1 hL U hweak E0 hE0 henergy
  let a := fun x => radialPowerMap (p / 2)⁻¹ (v x)
  have ha : AEStronglyMeasurable a (domainMeasure n Ω) :=
    (radialPowerMap_continuous (p / 2)⁻¹ (inv_pos.mpr (by linarith))).comp_aestronglyMeasurable hv
  have hgradlim : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (a x)) := by
    filter_upwards [hhalf, hlocal] with x hx hbx
    obtain ⟨N, hN⟩ := hbx
    exact tendsto_of_cappedHalfPower_tendsto p hp (ε ∘ φ) (L ∘ φ)
      (fun j => wkpGradientCLM (U (φ j)) x) (v x)
      (fun j => hε (φ j)) (fun j => hε1 (φ j)) (fun j => hL (φ j))
      (hεlim.comp hφ.tendsto_atTop) (hLlim.comp hφ.tendsto_atTop) N (fun j => hN (φ j)) hx
  obtain ⟨hmem, hi, hI⟩ := native_capped_gradient_limit_original_energy_fatou p hp (ε ∘ φ) (L ∘ φ)
    (fun j => hε (φ j)) (fun j => hε1 (φ j)) (fun j => hL (φ j))
    (hεlim.comp hφ.tendsto_atTop) (hLlim.comp hφ.tendsto_atTop) (fun j => U (φ j)) a ha E0 hE0
    (fun j => henergy (φ j)) hgradlim
  exact ⟨a, φ, hφ, ha, hmem, hi, hI, hgradlim⟩


end WeightedCalderon.CriticalRegularity
