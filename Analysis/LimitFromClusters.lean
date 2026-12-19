module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Scalar passage from actual sequence cluster bounds to a punctured limit

This elementary real-analysis helper extracts actual bounded cost
subsequences. The analytic cluster inequality is an explicit argument of
the helper and is discharged by actual Sobolev Gamma bounds in its use.
-/

@[expose] public section

namespace WeightedCalderon

open Filter Set
open scoped Topology

theorem eventual_lower_of_cluster_bound (F : ℝ → ℝ) (A M : ℝ)
    (hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 ≤ F t ∧ F t ≤ M)
    (hcluster : ∀ (τ : ℕ → ℝ), (∀ n, τ n ≠ 0) → Tendsto τ atTop (𝓝 0) →
      ∀ ℓ : ℝ, Tendsto (fun n => F (τ n)) atTop (𝓝 ℓ) → A ≤ ℓ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[≠] 0, A - ε < F t := by
  classical
  by_contra hgoal
  have hbad : ∃ᶠ t : ℝ in 𝓝[≠] 0, F t ≤ A - ε := by
    simpa only [Filter.Frequently, not_le] using hgoal
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRpos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hex (n : ℕ) : ∃ t : ℝ, t ≠ 0 ∧ 0 ≤ F t ∧ F t ≤ M ∧ F t ≤ A - ε ∧ |t| < (R n)⁻¹ := by
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < (R n)⁻¹ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr (hRpos n)))] with t ht
      have hd : dist t 0 < (R n)⁻¹ := ht
      simpa only [Real.dist_eq, sub_zero] using hd
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ht⟩ := (hbad.and_eventually (hne.and (hbound.and hnear))).exists
    exact ⟨t, ht.2.1, ht.2.2.1.1, ht.2.2.1.2, ht.1, ht.2.2.2⟩
  choose τ hτ using hex
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [R]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hδzero : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
  have hτnorm : Tendsto (fun n => |τ n|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) (fun n => (hτ n).2.2.2.2.le) hδzero
  have hτzero : Tendsto τ atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hτnorm)
  have hmem (n : ℕ) : F (τ n) ∈ Icc (0 : ℝ) M := ⟨(hτ n).2.1, (hτ n).2.2.1⟩
  obtain ⟨ℓ, _, φ, hφ, hlim⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) M)).isSeqCompact hmem
  have hlo : A ≤ ℓ := hcluster (fun n => τ (φ n)) (fun n => (hτ (φ n)).1)
    (hτzero.comp hφ.tendsto_atTop) ℓ hlim
  have hhi : ℓ ≤ A - ε := le_of_tendsto hlim (Eventually.of_forall (fun n => (hτ (φ n)).2.2.2.1))
  linarith

end WeightedCalderon
