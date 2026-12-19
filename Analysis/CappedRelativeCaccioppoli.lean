module

public import CappedRelativeCaccioppoliIntegrability

/-!
# Actual gradient-power Caccioppoli estimate with uniform ratio constants

One pair of prescribed-log derivative bounds is chosen before all positive
original epsilon and L, before every genuine weighted capped H1 unknown,
and before all nonnegative powers and auxiliary test caps. The proof
constructs the actual local H2 graph and all true nonlinear tests. The
constitutive weight remains inside both integrals; the external constants
are precisely min(1,p-1), max(1,p-1), and the prescribed log bounds.

This is a genuine uniform structural energy estimate, not yet a uniform
pointwise gradient bound or original critical-background C1 theorem.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_actual_capped_relative_gradient_caccioppoli {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p : ℝ) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ D1 D2 : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧
      (∀ x, ‖gradient b x‖ ≤ D1 ∧ ‖fderiv ℝ (gradient b) x‖ ≤ D2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω) = 0) →
      ∃ (W : WkpSpaceOn n 2 2 V) (F : WkpSpaceOn n 1 2 V),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
        ((wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => ⟪cappedRegularizedFlux p 1 ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ) ∧
        ∀ (r τ : ℝ), 0 ≤ r → 0 < τ →
        ∀ (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ)),
          tsupport η.toFun ⊆ V →
          Integrable (fun x => (η x) ^ 2 * cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x * weakSecondEnergy W x)
            (domainMeasure n V) ∧
          Integrable (cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W) (domainMeasure n V) ∧
          min 1 (p - 1) / 2 *
            (∫ x, (η x) ^ 2 * cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x * weakSecondEnergy W x ∂domainMeasure n V) ≤
              ∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V := by
  obtain ⟨_, D1, D2, _, hD1, hD2, hbound⟩ := exists_actual_log_weight_jet_bounds b hb hbc
  have hb1 (x : EuclideanSpace ℝ (Fin n)) : ‖gradient b x‖ ≤ D1 := (hbound x).2.1
  have hb2 (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (gradient b) x‖ ≤ D2 := (hbound x).2.2
  refine ⟨D1, D2, hD1, hD2, fun x => ⟨hb1 x, hb2 x⟩, ?_⟩
  intro ε hε L hL U hweak
  obtain ⟨W, F, hW, hF, henergy⟩ := exists_actual_capped_gradient_power_energy
    hΩ hΩb hV hVc hVΩ p ε L hp hε hL b hb hbc U hweak
  refine ⟨W, F, hW, hF, ?_⟩
  intro r τ hr hτ η hη
  let ψ := TestFunction.mul η η
  have hψ : tsupport ψ.toFun ⊆ V :=
    (show tsupport (fun y => η y * η y) ⊆ tsupport η.toFun from tsupport_mul_subset_left).trans hη
  have hψfun : ψ.toFun = fun y => (η y) ^ 2 := by
    funext y
    change η y * η y = (η y) ^ 2
    ring
  obtain ⟨hEi, hLi, hidentity⟩ := henergy r τ hr hτ ψ hψ
  rw [hψfun] at hEi hLi hidentity
  obtain ⟨hWi, hCi⟩ := actual_capped_relative_caccioppoli_terms_integrable p ε L hp hε hL
    D1 D2 hD1 hD2 r τ hr hτ η.toFun η.contDiff η.hasCompactSupport W
  have hpoint := actual_capped_relative_caccioppoli_pointwise hV
    (hΩb.subset (subset_closure.trans hVΩ)) p ε L hp hε hL b hb hbc
    D1 D2 hD1 hD2 hb1 hb2 W F hF r τ hr hτ η.toFun
    (η.contDiff.differentiable (by simp))
  have hmono : (∫ x, min 1 (p - 1) / 2 *
      ((η x) ^ 2 * cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x * weakSecondEnergy W x) ∂domainMeasure n V) ≤
      ∫ x, (cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W x -
        cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F x) +
          cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V := by
    apply integral_mono_ae (hWi.const_mul _) ((hEi.sub hLi).add hCi)
    simpa only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, mul_assoc] using! hpoint
  have hcancel : (∫ x, (cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W x -
      cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F x) +
        cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V) =
      ∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V := by
    calc
      _ = (∫ x, (cappedGradientPowerEnergy p ε L r τ (fun y => (η y) ^ 2) W -
          cappedGradientPowerLoad r τ (fun y => (η y) ^ 2) W F) x ∂domainMeasure n V) +
          ∫ x, cappedRelativeCaccioppoliCost p ε L r τ D1 D2 η.toFun W x ∂domainMeasure n V := by
        simpa only [Pi.sub_apply] using! integral_add (hEi.sub hLi) hCi
      _ = _ := by
        simp only [Pi.sub_apply]
        rw [integral_sub hEi hLi, hidentity, sub_self, zero_add]
  rw [integral_const_mul, hcancel] at hmono
  exact ⟨hWi, hCi, hmono⟩

end WeightedCalderon.CriticalRegularity
