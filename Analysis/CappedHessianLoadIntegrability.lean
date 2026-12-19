module

public import CappedPositiveTest
public import CappedWeightedForcingCancellation
public import CappedLiteralGradientEquation

/-!
# Actual integrability of the scalar prescribed-Hessian load

The true capped flux has an actual vector L2 class by its proved global
Lipschitz bound and the genuine weak gradient. A compact smooth scalar
test times the classical Hessian column of b is a genuine vector L2
function. Holder pairing therefore proves the actual load integrability.
No integral is used through its nonintegrable default value.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem capped_hessian_log_load_test_integrable {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVb : Bornology.IsBounded V)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (W : WkpSpaceOn n 2 2 V) (k : Fin n) (φ : NativeTest n) :
    Integrable (fun x => φ x *
      ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
        fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) (domainMeasure n V) := by
  obtain ⟨q,hq,_⟩ := exists_L2_flux_pairing_of_lipschitz hVb
    (cappedRegularizedFlux_lipschitz p 1 ε L hp (by norm_num) hε hL)
    (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hflux : MemLp (fun x => cappedRegularizedFlux p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) 2 (domainMeasure n V) :=
    (memLp_congr_ae hq).mpr (Lp.memLp (Lp.euclideanTuple q))
  have hg1 : ContDiff ℝ 1 (gradient b) :=
    (PDE.Analysis.contDiff_top_gradient hb).of_le (by simp)
  have hc : Continuous (fun x => fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)) :=
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => φ x • fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)
  have hHc : Continuous H := φ.contDiff.continuous.smul hc
  have hHsupport : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    intro x hx
    apply subset_tsupport φ.toFun
    change φ x ≠ 0
    intro hzero
    exact hx (by dsimp only [H]; rw [hzero,zero_smul])
  have hH : MemLp H 2 (domainMeasure n V) := hHc.memLp_of_hasCompactSupport hHsupport
  have hi : Integrable (fun x => ⟪cappedRegularizedFlux p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),H x⟫_ℝ) (domainMeasure n V) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hflux hH)
  simpa only [H,inner_smul_right] using hi


end WeightedCalderon.CriticalRegularity
