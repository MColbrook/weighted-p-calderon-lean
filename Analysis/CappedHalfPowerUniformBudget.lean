module

public import CappedHalfPowerH10Budget
public import CappedMoserInitialEnergy

/-!
# Uniform actual H10 graph bounds for the original half-power flux field

A fixed compact smooth cutoff and prescribed smooth logarithmic weight
produce one true native graph budget before every regularization and weak
unknown. The energy inequality, admissible nonlinear tests and local H2
representative are constructed from the source weak H1 equation. Only the
actual original-domain relative-energy integral is used, not a supplied
half-power graph or a higher regularity certificate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem native_relative_size_restrict_integral_le {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (U : WkpSpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV hVΩ U) :
    (∫ x, nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) x ∂domainMeasure n V) ≤
      ∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω := by
  have hgrad := capped_h2_gradient_restrict_ae hV hVΩ U W hW
  have heq : (∫ x, nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) x ∂domainMeasure n V) =
      ∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n V := by
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    unfold nativeCappedRelativeSize
    rw [hx]
  rw [heq]
  apply integral_mono_measure (domainMeasure_le hVΩ)
    (Eventually.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL _).le _) (sq_nonneg _))
    (nativeCappedRelativeSize_integrable p ε L hp hε hL U)

theorem cappedWeightedPowerMap_zero_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε L τ : ℝ) (a : E) :
    cappedWeightedPowerMap p ε L 0 τ a = cappedGradientBase ε L a ^ ((p - 2) / 4) • a := by
  simp only [cappedWeightedPowerMap, cappedRegularizedFlux, zero_div, zero_add, sub_self,
    Real.rpow_zero, one_mul, one_smul]

theorem exists_uniform_native_halfpower_H10_budget {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E0 : ℝ, 0 ≤ E0 →
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L → ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) →
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∃ T : Fin n → Wkp0SpaceOn n 1 2 V,
        (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n, baseCoordCLM (T i) x =
          η x * (cappedGradientBase ε L (wkpGradientCLM U x) ^ ((p - 2) / 4) • wkpGradientCLM U x) i) ∧
        (∑ i : Fin n, ‖T i‖ ^ 2) ≤ C * E0 := by
  obtain ⟨D1, D2, hD1, hD2, _, hfamily⟩ :=
    exists_actual_capped_relative_gradient_caccioppoli hΩ hΩb hV hVc hVΩ p hp b hb hbc
  obtain ⟨B0, B1, hB0, hB1, hηbound⟩ := smooth_compact_scalar_and_gradient_bounds
    η.toFun η.contDiff η.hasCompactSupport
  have hm : 0 < min 1 (p - 1) := lt_min (by norm_num) (by linarith)
  have hK := cappedCaccioppoliRatioBound_pos p D1 D2 hp hD2
  let A := B0 ^ 2 + B1 ^ 2
  let C := (1 + cappedSobolevStepFactor p 0 D1 D2) * A
  have hStep : 0 ≤ 1 + cappedSobolevStepFactor p 0 D1 D2 := by
    unfold cappedSobolevStepFactor
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, mul_nonneg hStep hA, ?_⟩
  intro E0 hE0 ε hε L hL U hweak henergy
  obtain ⟨W, F, hW, _, hcacc⟩ := hfamily ε hε L hL U hweak
  obtain ⟨_, _, hcacc0⟩ := hcacc 0 1 (by norm_num) (by norm_num) η hη
  obtain ⟨T, hbase, hnorm⟩ := weighted_halfpower_cutoff_full_H10_budget hV
    (hVc.isBounded.subset subset_closure) p ε L 0 1 D1 D2 hp hε hL (by norm_num) (by norm_num) hD1 hD2 η hη W hcacc0
  have hiS := nativeCappedRelativeSize_integrable p ε L hp hε hL (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hiBudget := weightedSizeCutoffBudget_integrable hV (hVc.isBounded.subset subset_closure)
    p ε L 0 1 hp hε hL (by norm_num) (by norm_num) W η.toFun η.contDiff η.hasCompactSupport
  have hbudget : (∫ x, weightedSizeCutoffBudget p ε L 0 1 η.toFun W x ∂domainMeasure n V) ≤
      A * (∫ x, nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) x ∂domainMeasure n V) := by
    have hh := integral_mono_ae hiBudget (hiS.const_mul A) ?_
    · simpa only [integral_const_mul] using! hh
    exact Eventually.of_forall fun x => by
      have hs0 : 0 ≤ nativeCappedRelativeSize p ε L (lowerOrderCLM (by omega : 1 ≤ 2) W) x :=
        mul_nonneg (Real.rpow_nonneg (cappedGradientBase_pos ε L hε hL _).le _) (sq_nonneg _)
      have hb0 : (η.toFun x) ^ 2 ≤ B0 ^ 2 := by
        have hh := (hηbound x).1
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hh 2
      have hb1 := pow_le_pow_left₀ (norm_nonneg _) (hηbound x).2 2
      have hsum : (η.toFun x) ^ 2 + ‖gradient η.toFun x‖ ^ 2 ≤ A := add_le_add hb0 hb1
      have hmul := mul_le_mul_of_nonneg_left hsum hs0
      unfold weightedSizeCutoffBudget cappedWeightedPowerSize cappedConstitutiveWeight cappedGradientTestWeight nativeCappedRelativeSize at *
      simp only [zero_div, Real.rpow_zero, mul_one] at *
      exact hmul.trans_eq (by ring)
  have hS := (native_relative_size_restrict_integral_le hV.measurableSet (subset_closure.trans hVΩ)
    p ε L hp hε hL U W hW).trans henergy
  have hgrad := capped_h2_gradient_restrict_ae hV.measurableSet (subset_closure.trans hVΩ) U W hW
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [hbase, hgrad] with x hx hgx
    intro i
    rw [hx i, cappedWeightedPowerMap_zero_test, hgx]
  · have hh := hnorm.trans (mul_le_mul_of_nonneg_left
      (hbudget.trans (mul_le_mul_of_nonneg_left hS hA)) hStep)
    exact hh.trans_eq (by dsimp [C]; ring)


end WeightedCalderon.CriticalRegularity
