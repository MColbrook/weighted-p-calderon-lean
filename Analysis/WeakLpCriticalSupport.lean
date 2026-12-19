module

public import CriticalSetDecay
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Actual critical-set support of singular weak Lp limits. Bounded actual
restriction and Hahn--Banach transport the proved strong critical-set
decay to the actual weak limit; vanishing is a derived conclusion. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakLpSupport

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section General

variable {P : ℝ≥0∞} [Fact (1 ≤ P)]

def restrictionLp (Z : Set X) : Lp E P μ →L[ℝ] Lp E P (μ.restrict Z) :=
  Lp.LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := Z)))

theorem coeFn_restrictionLp (Z : Set X) (G : Lp E P μ) :
    restrictionLp Z G =ᵐ[μ.restrict Z] G :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := μ) (s := Z))) G

theorem ae_zero_of_restriction_zero (Z : Set X) (G : Lp E P μ)
    (hz : restrictionLp Z G = 0) : G =ᵐ[μ.restrict Z] (fun _ => (0 : E)) := by
  have hr := coeFn_restrictionLp Z G
  rw [hz] at hr
  exact hr.symm.trans (Lp.coeFn_zero E P (μ.restrict Z))

theorem ae_zero_of_weak_and_strong_restriction (Z : Set X)
    (b : ℕ → Lp E P μ) (v : Lp E P μ) {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (hweak : ∀ ell : StrongDual ℝ (Lp E P μ), Tendsto (fun n => ell (b n)) l (𝓝 (ell v)))
    (hnorm : Tendsto (fun n => ‖restrictionLp Z (b n)‖) atTop (𝓝 0)) :
    v =ᵐ[μ.restrict Z] (fun _ => (0 : E)) := by
  let R : Lp E P μ →L[ℝ] Lp E P (μ.restrict Z) := restrictionLp Z
  have hstrong : Tendsto (fun n => R (b n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hnorm
  have hdual (ell : StrongDual ℝ (Lp E P (μ.restrict Z))) : ell (R v) = 0 := by
    have hw : Tendsto (fun n => ell (R (b n))) l (𝓝 (ell (R v))) := by
      simpa only [ContinuousLinearMap.comp_apply] using hweak (ell.comp R)
    have hs : Tendsto (fun n => ell (R (b n))) l (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (ell.continuous.tendsto (0 : Lp E P (μ.restrict Z))).comp (hstrong.mono_left hl)
    exact tendsto_nhds_unique hw hs
  obtain ⟨ell, _, hell⟩ := exists_dual_vector'' ℝ (R v)
  have hz : R v = 0 := norm_eq_zero.mp (hell.symm.trans (hdual ell))
  exact ae_zero_of_restriction_zero Z v hz

end General

theorem critical_zero_of_costs_and_weak_limit {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (c M : ℝ) (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c)
    (γ : X → ℝ) (a : X → E) (Z : Set X)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (hcritical : ∀ᵐ x ∂μ.restrict Z, a x = 0)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → Lp E (ENNReal.ofReal p) μ) (v : Lp E (ENNReal.ofReal p) μ)
    {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    (hweak : ∀ ell : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ),
      Tendsto (fun n => ell (b n)) l (𝓝 (ell v)))
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) μ)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) ≤ M) :
    v =ᵐ[μ.restrict Z] (fun _ => (0 : E)) := by
  have hcriticalLp := tendsto_critical_set_Lp p c M hp hp2 hc γ a Z hγ hcritical
    τ hτne hτ (fun n => (b n : X → E)) (fun n => Lp.memLp (b n)) hFi hbound
  have hnorm (n : ℕ) : ‖restrictionLp Z (b n)‖ =
      (eLpNorm (b n) (ENNReal.ofReal p) (μ.restrict Z)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictionLp Z (b n))]
  apply ae_zero_of_weak_and_strong_restriction Z b v hl hweak
  simpa only [hnorm] using hcriticalLp

end WeightedCalderon.WeakLpSupport

end
