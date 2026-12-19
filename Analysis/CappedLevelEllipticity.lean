module

public import CappedRelativeEnergy
public import CappedUniformSize

/-!
# Uniform genuine ellipticity on nonzero gradient levels

For a fixed positive lower level and fixed finite upper gradient cap,
actual capped tensors have positive lower ellipticity and finite operator
bounds chosen before epsilon in (0,1] and L>=1. The proof retains the
constitutive weight and proves its true range on that annulus. It does
not assert a positive original-parameter-uniform lower bound at zero.
These are pointwise structural estimates, not an assumed regularity or
linearized-solver certificate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cappedGradientBase_bounds_on_level (δ N ε L : ℝ)
    (hδ : 0 < δ) (hN : δ ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (a : E) (halow : δ ≤ ‖a‖) (hahi : ‖a‖ ≤ N) :
    δ^2/(1+N^2) ≤ cappedGradientBase ε L a ∧
      cappedGradientBase ε L a ≤ 1+N^2 := by
  have hNp : 0 < N := hδ.trans_le hN
  have hsqlo : δ^2 ≤ ‖a‖^2 := pow_le_pow_left₀ hδ.le halow 2
  have hsqhi : ‖a‖^2 ≤ N^2 := pow_le_pow_left₀ (norm_nonneg _) hahi 2
  constructor
  · calc
      δ^2/(1+N^2) ≤ ‖a‖^2/(1+N^2) := div_le_div_of_nonneg_right hsqlo (by positivity)
      _ ≤ ‖a‖^2/(1+‖a‖^2) := div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) (by linarith)
      _ ≤ cappedGradientBase ε L a := cappedGradientBase_ge_norm_fraction ε L hε.le hL a
  · exact (cappedGradientBase_le_epsilon_norm_sq ε L (zero_lt_one.trans_le hL) a).trans
      (by linarith)

theorem exists_uniform_capped_tensor_bounds_on_level (p δ N : ℝ)
    (hp : 1 < p) (hδ : 0 < δ) (hN : δ ≤ N) :
    ∃ α Λ : ℝ, 0 < α ∧ 0 ≤ Λ ∧
      ∀ ε L : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ a : E, δ ≤ ‖a‖ → ‖a‖ ≤ N →
        ‖cappedRegularizedTensor p 1 ε L a‖ ≤ Λ ∧
        ∀ v : E, α*‖v‖^2 ≤ ⟪cappedRegularizedTensor p 1 ε L a v,v⟫_ℝ := by
  let B0 := δ^2/(1+N^2)
  let B1 := 1+N^2
  let r := (p-2)/2
  let ρ0 := min (B0^r) (B1^r)
  let ρ1 := max (B0^r) (B1^r)
  have hB0 : 0 < B0 := div_pos (sq_pos_of_pos hδ) (by positivity)
  have hB1 : 0 < B1 := by dsimp only [B1]; positivity
  have hρ0 : 0 < ρ0 := lt_min (Real.rpow_pos_of_pos hB0 _) (Real.rpow_pos_of_pos hB1 _)
  have hρ1 : 0 ≤ ρ1 := (Real.rpow_nonneg hB0.le _).trans (le_max_left _ _)
  have hm : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  refine ⟨ρ0*min 1 (p-1),ρ1*max 1 (p-1),mul_pos hρ0 hm,mul_nonneg hρ1 hM,?_⟩
  intro ε L hε hε1 hL a halow hahi
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hlo,hhi⟩ := cappedGradientBase_bounds_on_level δ N ε L hδ hN hε hε1 hL a halow hahi
  have hbase := cappedGradientBase_pos ε L hε hLp a
  have hpow : ρ0 ≤ cappedGradientBase ε L a^r ∧ cappedGradientBase ε L a^r ≤ ρ1 := by
    by_cases hr : 0 ≤ r
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hB0.le hlo hr),
        (Real.rpow_le_rpow hbase.le hhi hr).trans (le_max_right _ _)⟩
    · have hr' : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
      exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hbase hhi hr'),
        (Real.rpow_le_rpow_of_nonpos hB0 hlo hr').trans (le_max_left _ _)⟩
  constructor
  · have ht := capped_tensor_relative_opNorm_le p 1 ε L hp (by norm_num) hε hLp a
    simp only [one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hpow.2 hM)
  · intro v
    have ht := (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hLp a v).1
    rw [real_inner_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow.1 hm.le)
      (sq_nonneg _)).trans (by simpa only [one_mul] using ht)


end WeightedCalderon.CriticalRegularity
