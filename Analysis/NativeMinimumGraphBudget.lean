module

public import CappedMinimumEnergyBudget
public import CappedMinimumExponent
public import NativeLowerExponentTrace
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ExponentRestriction
public import PDE.Spaces.Sobolev.Inequalities.Poincare.FiniteExponent

/-!
# Uniform actual global scalar Sobolev graph budget at min(p,2)

The literal relative-energy budget controls the exponent-lowered gradient.
Actual zero-trace preservation and genuine bounded-domain Poincare then
control the complete native scalar graph in the fixed original affine
trace class. Constants are chosen before every regularization/unknown.
Author: Codex AI; reuse PDEAtlas/Mathlib as imported.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n Ω)]

theorem native_capped_minimum_gradient_norm_budget
    (hΩb : Bornology.IsBounded Ω) (p ε L : ℝ) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (U : WkpSpaceOn n 1 2 Ω) (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0) :
    ‖wkpGradientCLM (lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p) U)‖ ≤
      ((domainMeasure n Ω).real univ + (2 : ℝ) ^ |(p - 2) / 2| * E0) ^ (min p 2)⁻¹ := by
  let q := cappedMinimumExponent p
  let V := lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p) U
  have hqreal : (q : ENNReal).toReal = min p 2 := by
    rw [ENNReal.coe_toReal]
    exact cappedMinimumExponent_coe p hp
  have hq0 : (q : ENNReal) ≠ 0 := by
    have hh := cappedMinimumExponent_gt_one p hp
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (show (1 : ENNReal) ≤ q from Fact.out))
  have hqtop : (q : ENNReal) ≠ ∞ := ENNReal.coe_ne_top
  obtain ⟨_, hbudget⟩ := native_capped_minimum_power_integral_budget hΩb p ε L hp hε hε1 hL U E0 henergy
  have hgrad := lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) U
  have hInt : (∫ x, ‖wkpGradientCLM V x‖ ^ (q : ENNReal).toReal ∂domainMeasure n Ω) =
      ∫ x, ‖wkpGradientCLM U x‖ ^ min p 2 ∂domainMeasure n Ω := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx, hqreal]
  have hI0 : 0 ≤ ∫ x, ‖wkpGradientCLM V x‖ ^ (q : ENNReal).toReal ∂domainMeasure n Ω :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hnorm : ‖wkpGradientCLM V‖ =
      (∫ x, ‖wkpGradientCLM V x‖ ^ (q : ENNReal).toReal ∂domainMeasure n Ω) ^ ((q : ENNReal).toReal)⁻¹ := by
    rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm hq0 hqtop (Lp.memLp (wkpGradientCLM V)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  change ‖wkpGradientCLM V‖ ≤ _
  rw [hnorm]
  have hh := Real.rpow_le_rpow hI0 (hInt.trans_le hbudget) (by positivity : 0 ≤ ((q : ENNReal).toReal)⁻¹)
  simpa only [hqreal] using hh

theorem exists_uniform_capped_minimum_graph_budget
    (hn : 0 < n) (hΩb : Bornology.IsBounded Ω) (p : ℝ) (hp : 1 < p)
    (G : WkpSpaceOn n 1 2 Ω) (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) →
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ‖lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p) U‖ ≤ D := by
  let q := cappedMinimumExponent p
  let J : WkpSpaceOn n 1 2 Ω →L[ℝ] WkpSpaceOn n 1 q Ω :=
    lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p)
  obtain ⟨C, hP⟩ := exists_norm_le_wkpGradientCLM hn hΩb
    (show (1 : NNReal) ≤ q from (cappedMinimumExponent_gt_one p hp).le)
  let H := ((domainMeasure n Ω).real univ + (2 : ℝ) ^ |(p - 2) / 2| * E0) ^ (min p 2)⁻¹
  have hH : 0 ≤ H := Real.rpow_nonneg (by positivity) _
  let D := ‖J G‖ + C * (H + ‖wkpGradientCLM (J G)‖)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro ε hε hε1 L hL U htrace henergy
  have hz : J U - J G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := q) (Ω := Ω) := by
    have hh := lowerExponent_preserves_native_zeroTrace (cappedMinimumExponent_ennreal_le_two p)
      (⟨U - G, htrace⟩ : Wkp0SpaceOn n 1 2 Ω)
    simpa only [map_sub] using! hh
  have hpoincare := hP (⟨J U - J G, hz⟩ : Wkp0SpaceOn n 1 q Ω)
  have hg : ‖wkpGradientCLM (J U)‖ ≤ H :=
    native_capped_minimum_gradient_norm_budget hΩb p ε L hp hε hε1 hL U E0 hE0 henergy
  have hdiff : ‖wkpGradientCLM (J U - J G)‖ ≤ H + ‖wkpGradientCLM (J G)‖ := by
    rw [map_sub]
    exact (norm_sub_le (wkpGradientCLM (J U)) (wkpGradientCLM (J G))).trans (add_le_add hg le_rfl)
  have hcenter : ‖J U - J G‖ ≤ (C : ℝ) * (H + ‖wkpGradientCLM (J G)‖) :=
    hpoincare.trans (mul_le_mul_of_nonneg_left hdiff C.coe_nonneg)
  have hsum : ‖J U‖ ≤ ‖J G‖ + ‖J U - J G‖ := by
    have heq : J U = J G + (J U - J G) := by abel
    calc
      _ = ‖J G + (J U - J G)‖ := congrArg norm heq
      _ ≤ _ := norm_add_le _ _
  exact hsum.trans (add_le_add le_rfl hcenter)


end WeightedCalderon.CriticalRegularity
