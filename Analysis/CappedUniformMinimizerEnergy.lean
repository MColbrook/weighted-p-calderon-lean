module

public import CappedUniformSize
public import CappedWeightedWeak
public import CappedFluxPairing

/-!
# Uniform initial relative-energy budget for actual capped minimizers

The true prescribed-boundary variational solution is constructed. A bound
on the prescribed datum's actual gradient gives one relative-energy budget
before all epsilon in (0,1] and L>=1. No bound on the unknown gradient is
supplied. All integrability is derived from actual native L2 flux/gradient
classes; the density comparison uses the true convex radial primitive.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def nativeCappedRelativeSize {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (U : WkpSpaceOn n 1 2 Ω) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cappedGradientBase ε L (wkpGradientCLM U x) ^ ((p - 2) / 2) * ‖wkpGradientCLM U x‖ ^ 2

theorem nativeCappedRelativeSize_integrable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (p ε L : ℝ)
    (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (U : WkpSpaceOn n 1 2 Ω) :
    Integrable (nativeCappedRelativeSize p ε L U) (domainMeasure n Ω) := by
  have hi := (cappedFluxLp_integrable_pair p ε L hp hε hL (wkpGradientCLM U) (wkpGradientCLM U)).1
  simpa only [nativeCappedRelativeSize, cappedRegularizedFlux, one_mul,
    real_inner_smul_left, real_inner_self_eq_norm_sq] using! hi

theorem capped_minimizer_relative_energy_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n Ω)]
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγm : Measurable γ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω, c ≤ γ x)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (G : WkpSpaceOn n 1 2 Ω) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ᵐ x ∂domainMeasure n Ω, ‖wkpGradientCLM G x‖ ≤ B)
    (ε L : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (U : WkpSpaceOn n 1 2 Ω)
    (hmin : weightedCappedEnergy p γ ε L U ≤ weightedCappedEnergy p γ ε L G) :
    (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤
      (domainMeasure n Ω).real univ * (C * (1 + B ^ 2) ^ max 1 (p / 2)) /
        (c * cappedRelativeEnergyConstant p) := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  have hγp := hlower.mono fun _ hx => hc.le.trans hx
  have hiU := weightedCappedEnergy_integrable p hp γ C hupper hγm.aestronglyMeasurable hγp ε L hε hLp U
  have hiG := weightedCappedEnergy_integrable p hp γ C hupper hγm.aestronglyMeasurable hγp ε L hε hLp G
  have hiS := nativeCappedRelativeSize_integrable p ε L hp hε hLp U
  have hCρ := cappedRelativeEnergyConstant_pos p
  have hlow : (c * cappedRelativeEnergyConstant p) *
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ weightedCappedEnergy p γ ε L U := by
    have hh := integral_mono_ae (hiS.const_mul (c * cappedRelativeEnergyConstant p)) hiU ?_
    · simpa only [integral_const_mul, weightedCappedEnergy] using hh
    filter_upwards [hlower, hγp] with x hx hx0
    have hs : 0 ≤ nativeCappedRelativeSize p ε L U x := by
      unfold nativeCappedRelativeSize
      exact mul_nonneg (Real.rpow_nonneg
        (cappedGradientBase_pos ε L hε hLp (wkpGradientCLM U x)).le _) (sq_nonneg _)
    have hF := cappedEnergyDensity_relative_lower p ε L hp hε hLp (wkpGradientCLM U x)
    have hcoeff := mul_le_mul_of_nonneg_right hx (mul_nonneg hCρ.le hs)
    have hmult := mul_le_mul_of_nonneg_left hF hx0
    dsimp [nativeCappedRelativeSize] at hs hcoeff ⊢
    nlinarith only [hcoeff, hmult]
  have hup : weightedCappedEnergy p γ ε L G ≤
      (domainMeasure n Ω).real univ * (C * (1 + B ^ 2) ^ max 1 (p / 2)) := by
    have hh := integral_mono_ae hiG (integrable_const (C * (1 + B ^ 2) ^ max 1 (p / 2))) ?_
    · simpa only [weightedCappedEnergy, integral_const, smul_eq_mul] using hh
    filter_upwards [hG, hupper, hγp] with x hx hγx hγx0
    have hs := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖wkpGradientCLM G x‖ ^ 2)
      (show 1 + ‖wkpGradientCLM G x‖ ^ 2 ≤ 1 + B ^ 2 from by linarith)
      (zero_le_one.trans (le_max_left (1 : ℝ) (p / 2)))
    have hF := (cappedEnergyDensity_uniform_upper p ε L hp hε hε1 hL (wkpGradientCLM G x)).trans hpow
    exact mul_le_mul hγx hF
      (cappedEnergyDensity_nonneg p 1 ε L hp (by norm_num) hε hLp (wkpGradientCLM G x)) hC
  apply (le_div_iff₀ (mul_pos hc hCρ)).2
  simpa only [mul_comm] using! hlow.trans (hmin.trans hup)

theorem exists_uniform_capped_weak_Dirichlet_relative_energy {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγm : Measurable γ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω, c ≤ γ x)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (G : WkpSpaceOn n 1 2 Ω) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ᵐ x ∂domainMeasure n Ω, ‖wkpGradientCLM G x‖ ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∃ U : WkpSpaceOn n 1 2 Ω,
        U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
        (∀ V : Wkp0SpaceOn n 1 2 Ω,
          Integrable (nativeCappedFluxPair p γ ε L U V) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p γ ε L U V x ∂domainMeasure n Ω) = 0) ∧
        Integrable (nativeCappedRelativeSize p ε L U) (domainMeasure n Ω) ∧
        (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E := by
  letI : IsFiniteMeasure (domainMeasure n Ω) := ⟨by
    change volume.restrict Ω univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  let E := (domainMeasure n Ω).real univ * (C * (1 + B ^ 2) ^ max 1 (p / 2)) /
    (c * cappedRelativeEnergyConstant p)
  have hCρ := cappedRelativeEnergyConstant_pos p
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨E, hE, ?_⟩
  intro ε hε hε1 L hL
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨U, htrace, hmin, hweak⟩ := exists_weighted_capped_weak_Dirichlet_solution
    hn hΩb p hp γ hγm c C hc hC hlower hupper ε L hε hLp G
  refine ⟨U, htrace, hweak, nativeCappedRelativeSize_integrable p ε L hp hε hLp U, ?_⟩
  apply capped_minimizer_relative_energy_bound p hp γ hγm c C hc hC hlower hupper G B hB hG
    ε L hε hε1 hL U
  exact hmin G (by simp only [sub_self]; exact (wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω)).toSubmodule.zero_mem)


end WeightedCalderon.CriticalRegularity
