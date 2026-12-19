module

public import CappedMomentRecurrence

/-!
# Actual localized weighted cutoff budget from previous local integrability

Compact cutoff support, the true vanishing gradient outside that support,
and actual bounded multipliers convert local weighted-size integrability
into the global test budget. The integral constant is exactly 1+G^2 for
cutoff values in [0,1] and gradient norm at most G.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem integrable_localized_nonnegative_budget
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    (R v : α → ℝ) (hR : AEStronglyMeasurable R μ) (hv : AEStronglyMeasurable v μ)
    (hR0 : ∀ x, 0 ≤ R x) (hv0 : ∀ x, 0 ≤ v x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x, v x ≤ B) (hzero : ∀ x ∉ S, v x = 0)
    (hlocal : Integrable R (μ.restrict S)) :
    Integrable (fun x => R x * v x) μ ∧
      (∫ x, R x * v x ∂μ) ≤ B * (∫ x in S, R x ∂μ) := by
  have hiR : Integrable (S.indicator R) μ := (integrable_indicator_iff hS).2 hlocal
  have hiDom := hiR.const_mul B
  have hd (x : α) : ‖R x * v x‖ ≤ B * S.indicator R x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hR0 x) (hv0 x))]
      exact (mul_le_mul_of_nonneg_left (hbound x) (hR0 x)).trans_eq (by ring)
    · rw [hzero x hx, mul_zero, norm_zero, indicator_of_notMem hx, mul_zero]
  have hi : Integrable (fun x => R x * v x) μ :=
    hiDom.mono' (hR.mul hv) (Eventually.of_forall hd)
  refine ⟨hi, ?_⟩
  have hh := integral_mono_ae hi hiDom (Eventually.of_forall fun x =>
    (le_abs_self (R x * v x)).trans (by simpa only [Real.norm_eq_abs] using hd x))
  simpa only [integral_const_mul, integral_indicator hS] using hh

theorem native_cutoff_gradient_eq_zero_of_notMem {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hs : tsupport η.toFun ⊆ S) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ S) :
    gradient η.toFun x = 0 := by
  have hxs : x ∉ tsupport η.toFun := fun h => hx (hs h)
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ η.toFun x) = 0
  rw [fderiv_of_notMem_tsupport ℝ hxs, map_zero]

theorem normalized_cutoff_budget_of_local_size {n : ℕ}
    {V S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (p ε L r : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (W : WkpSpaceOn n 2 2 V)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hs : tsupport η.toFun ⊆ S) (hrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (G : ℝ) (hG : 0 ≤ G) (hgrad : ∀ x, ‖gradient η.toFun x‖ ≤ G)
    (hprevious : Integrable (fun x => normalizedCappedPowerSize p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) ((domainMeasure n V).restrict S)) :
    Integrable (normalizedWeightedSizeCutoffBudget p ε L r η.toFun W) (domainMeasure n V) ∧
      (∫ x, normalizedWeightedSizeCutoffBudget p ε L r η.toFun W x ∂domainMeasure n V) ≤
        (1 + G ^ 2) * (∫ x in S, normalizedCappedPowerSize p ε L r
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂domainMeasure n V) := by
  let R := fun x => normalizedCappedPowerSize p ε L r
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  let v := fun x => (η x) ^ 2 + ‖gradient η.toFun x‖ ^ 2
  have hR : AEStronglyMeasurable R (domainMeasure n V) :=
    normalizedCappedPowerSize_aestronglyMeasurable p ε L r hε hL
      (Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)))
  have hv : AEStronglyMeasurable v (domainMeasure n V) := by
    exact (η.contDiff.continuous.aestronglyMeasurable.pow 2).add
      (((PDE.Analysis.contDiff_top_gradient η.contDiff).continuous.aestronglyMeasurable.norm).pow 2)
  have hR0 (x) : 0 ≤ R x := normalizedCappedPowerSize_nonneg p ε L r hε hL _
  have hv0 (x) : 0 ≤ v x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb (x) : v x ≤ 1 + G ^ 2 := by
    have he : (η x) ^ 2 ≤ 1 := by nlinarith only [(hrange x).1, (hrange x).2]
    have hg := pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2
    exact add_le_add he hg
  have hz (x) (hx : x ∉ S) : v x = 0 := by
    have hη : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    change (η.toFun x) ^ 2 + ‖gradient η.toFun x‖ ^ 2 = 0
    change η.toFun x = 0 at hη
    rw [hη, native_cutoff_gradient_eq_zero_of_notMem η hs x hx, norm_zero]
    norm_num
  exact integrable_localized_nonnegative_budget (domainMeasure n V) hS R v hR hv hR0 hv0
    (1 + G ^ 2) (by positivity) hb hz hprevious


end WeightedCalderon.CriticalRegularity
