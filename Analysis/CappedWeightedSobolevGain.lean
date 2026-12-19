module

public import CappedWeightedPowerCutoff
public import CappedWeightedPowerSize
public import CappedRelativeCaccioppoliIntegrability
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.UniformSobolev

/-!
# Actual weighted half-power Sobolev gain

A Sobolev constant is chosen before all original/auxiliary regularization
parameters and powers. Genuine H10 cutoff graphs are constructed, their
actual Lq bases are obtained by PDEAtlas's proved zero-boundary Sobolev
inequality, and their derivative energy is bounded by the true weighted
weak Hessian and size. The r-dependent chain-rule factor remains explicit.
No Sobolev graph, forcing regularity or gradient norm bound is supplied.
Reuse: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, uniform zero-boundary Sobolev theorem.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def weightedCutoffEnergyBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L r τ : ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : WkpSpaceOn n 2 2 V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * (cappedPowerFactor p r) ^ 2 * (η x) ^ 2 *
    cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x * weakSecondEnergy W x +
  2 * cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2

theorem real_L2_norm_sq_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_self_eq_norm_sq (g x)

theorem weightedCutoffEnergyBudget_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (W : WkpSpaceOn n 2 2 V) : Integrable (weightedCutoffEnergyBudget p ε L r τ η W) (domainMeasure n V) := by
  obtain ⟨hweighted, _⟩ := actual_capped_relative_caccioppoli_terms_integrable
    p ε L hp hε hL 0 0 (by norm_num) (by norm_num) r τ hr hτ η hη hηc W
  have hlow := weightedPowerSize_cutoff_gradient_integrable hV hVb p ε L r τ hp hε hL hr hτ W η hη hηc
  have heq : weightedCutoffEnergyBudget p ε L r τ η W = fun x =>
      (2 * (cappedPowerFactor p r) ^ 2) * ((η x) ^ 2 * cappedConstitutiveWeight p ε L W x *
        cappedGradientTestWeight r τ W x * weakSecondEnergy W x) +
        2 * (cappedWeightedPowerSize p ε L r τ W x * ‖gradient η x‖ ^ 2) := by
    funext x
    unfold weightedCutoffEnergyBudget
    ring
  rw [heq]
  exact (hweighted.const_mul _).add (hlow.const_mul 2)

theorem exists_actual_weighted_power_sobolev_gain {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p ε L r τ : ℝ), 1 < p → 0 < ε → 0 < L → 0 ≤ r → 0 < τ →
      ∀ W : WkpSpaceOn n 2 2 V,
      ∀ (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
        tsupport η.toFun ⊆ V →
        ∃ U : Fin n → Wkp0SpaceOn n 1 2 V,
          (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n,
            baseCoordCLM (U i) x = η x * cappedWeightedPowerMap p ε L r τ
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
          (∀ i, MemLp (baseCoordCLM (U i)) q (domainMeasure n V)) ∧
          Integrable (weightedCutoffEnergyBudget p ε L r τ η.toFun W) (domainMeasure n V) ∧
          (∑ i : Fin n, ((eLpNorm (baseCoordCLM (U i)) q (domainMeasure n V)).toReal) ^ 2) ≤
            C ^ 2 * (∫ x, weightedCutoffEnergyBudget p ε L r τ η.toFun W x ∂domainMeasure n V) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, hC, hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains hVb hnr hq2 hq
  refine ⟨C, hC, ?_⟩
  intro p ε L r τ hp hε hL hr hτ W η hη
  obtain ⟨U, hbase, _, henergy⟩ := exists_actual_weighted_power_H10_cutoffs hV hVb
    p ε L r τ hp hε hL hr hτ W η hη
  have hmem (i : Fin n) : MemLp (baseCoordCLM (U i)) q (domainMeasure n V) :=
    (hSob V hV Subset.rfl (U i)).1
  have hnorm (i : Fin n) :
      (eLpNorm (baseCoordCLM (U i)) q (domainMeasure n V)).toReal ≤
        C * ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V)‖ := by
    have hb := (hSob V hV Subset.rfl (U i)).2
    have hh := (ENNReal.toReal_le_toReal (hmem i).eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr hb
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] using hh
  have hnormsum : (∑ i : Fin n, ((eLpNorm (baseCoordCLM (U i)) q (domainMeasure n V)).toReal) ^ 2) ≤
      C ^ 2 * (∑ i : Fin n, ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V)‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg (hnorm i) 2
  have hgradint (i : Fin n) : Integrable (fun x => ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V) x‖ ^ 2)
      (domainMeasure n V) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (wkpGradientCLM (U i : WkpSpaceOn n 1 2 V))).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hsumint := integrable_finsetSum Finset.univ (fun i _ => hgradint i)
  have hbudget := weightedCutoffEnergyBudget_integrable hV hVb p ε L r τ hp hε hL hr hτ
    η.toFun η.contDiff η.hasCompactSupport W
  have hmono : (∫ x, ∑ i : Fin n, ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V) x‖ ^ 2 ∂domainMeasure n V) ≤
      ∫ x, weightedCutoffEnergyBudget p ε L r τ η.toFun W x ∂domainMeasure n V := by
    apply integral_mono_ae hsumint hbudget
    filter_upwards [henergy] with x hx
    simpa only [weightedCutoffEnergyBudget, cappedWeightedPowerSize, mul_assoc] using! hx
  have hnormeq : (∑ i : Fin n, ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V)‖ ^ 2) =
      ∫ x, ∑ i : Fin n, ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V) x‖ ^ 2 ∂domainMeasure n V := by
    rw [integral_finsetSum Finset.univ (fun i _ => hgradint i)]
    exact Finset.sum_congr rfl fun i _ => real_L2_norm_sq_integral _ _
  refine ⟨U, hbase, hmem, hbudget, ?_⟩
  rw [hnormeq] at hnormsum
  exact hnormsum.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg C))


end WeightedCalderon.CriticalRegularity
