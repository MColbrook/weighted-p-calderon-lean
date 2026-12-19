module

public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

/-!
# Actual strong L1 convergence from a bounded higher-Lq a.e. limit

Holder gives the explicit small-set bound C*measure(S)^(1-1/q), with a
strictly positive exponent. This constructs uniform integrability from
the true higher-Lq budget. Finite measure supplies tightness, and genuine
Fatou/Vitali construct limiting L1 membership and strong convergence.
Author: Codex AI; reuse Mathlib Holder/Fatou/Vitali.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

theorem unifIntegrable_one_of_uniform_higher_Lp_bound
    (μ : Measure α) {q : ENNReal} (hq : 1 < q) (hqtop : q ≠ ∞)
    (f : ι → α → E) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (C : NNReal) (hbound : ∀ i, eLpNorm (f i) q μ ≤ C) :
    UnifIntegrable f 1 μ := by
  let a := 1 - q.toReal⁻¹
  have hqr : (1 : ℝ) < q.toReal := by
    have hh := (ENNReal.toReal_lt_toReal (by simp : (1 : ENNReal) ≠ ∞) hqtop).2 hq
    simpa only [ENNReal.toReal_one] using hh
  have ha : 0 < a := sub_pos.mpr (inv_lt_one_of_one_lt₀ hqr)
  have hlocal (i : ι) (s : Set α) : eLpNorm (f i) 1 (μ.restrict s) ≤ (C : ENNReal) * (μ s) ^ a := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) (p := (1 : ENNReal)) hq.le (hf i).restrict
    have hres : eLpNorm (f i) q (μ.restrict s) ≤ C :=
      (eLpNorm_mono_measure (f i) Measure.restrict_le_self).trans (hbound i)
    simpa only [ENNReal.toReal_one, div_one, one_div, Measure.restrict_apply_univ, a] using
      hh.trans (mul_le_mul_of_nonneg_right hres (by positivity))
  have hmajorant (δ : ENNReal) :
      (⨆ (i : ι) (s : Set α) (_ : μ s ≤ δ), eLpNorm (f i) 1 (μ.restrict s)) ≤ (C : ENNReal) * δ ^ a := by
    apply iSup_le
    intro i
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    exact (hlocal i s).trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hs ha.le) (by positivity))
  have hpwr : Tendsto (fun δ : ENNReal => δ ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos ha] using (ENNReal.continuous_rpow_const (y := a)).tendsto (0 : ENNReal)
  have hlim : Tendsto (fun δ : ENNReal => (C : ENNReal) * δ ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpwr (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hmajorant

theorem memLp_one_and_tendsto_L1_of_uniform_higher_Lp_bound_ae
    (μ : Measure α) [IsFiniteMeasure μ] {q : ENNReal} (hq : 1 < q) (hqtop : q ≠ ∞)
    (f : ℕ → α → E) (g : α → E) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (C : NNReal) (hbound : ∀ i, eLpNorm (f i) q μ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    MemLp g 1 μ ∧ Tendsto (fun j => eLpNorm (f j - g) 1 μ) atTop (𝓝 0) := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hgbound : eLpNorm g q μ ≤ C := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hf hg hlim
  have hgq : MemLp g q μ := hgbound.trans_lt ENNReal.coe_lt_top
  have hg1 : MemLp g 1 μ := hgq.mono_exponent hq.le
  have hui := unifIntegrable_one_of_uniform_higher_Lp_bound μ hq hqtop f hf C hbound
  have htight : UnifTight f 1 μ := by
    intro ε hε
    refine ⟨univ, measure_ne_top μ univ, ?_⟩
    intro i
    simp
  exact ⟨hg1, tendsto_Lp_of_tendsto_ae le_rfl (by simp) hf hg1 hui htight hlim⟩


end WeightedCalderon.CriticalRegularity
