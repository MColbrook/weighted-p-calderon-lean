module

public import NativeComponentNormalization
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-!
# Actual uniqueness of independently constructed local gradient systems

Two genuine H2 graphs with the same actual H1 restriction agree by native
weak-derivative graph base injectivity. Their true vector infinity classes
then agree by AE uniqueness. This allows separately proved actual source
branches to be combined on the same W and Q, without assuming a common
representative or identifying existential witnesses by fiat.
Author: Codex AI; reuse pinned PDEAtlas actual graph
base injectivity and order-restriction identities, Apache2.0.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_second_order_eq_of_lowerOrder_eq
    {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (W Z : WkpSpaceOn n 2 2 V)
    (h : lowerOrderCLM (by omega : 1 ≤ 2) W=lowerOrderCLM (by omega : 1 ≤ 2) Z) : W=Z := by
  apply wkpBaseCoordinateCLM_injective hV
  have hb := congrArg (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := V)) h
  simpa only [wkpBaseCoordinateCLM_lowerOrderCLM] using hb

theorem native_actual_localized_gradient_system_unique
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hsub : V ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (W Z : WkpSpaceOn n 2 2 V)
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM hV.measurableSet hsub U)
    (hZ : lowerOrderCLM (by omega : 1 ≤ 2) Z=restrictCLM hV.measurableSet hsub U)
    (Q S : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (hQ : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
    (hS : (S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) Z)) : W=Z ∧ Q=S := by
  have hLower := hW.trans hZ.symm
  refine ⟨native_second_order_eq_of_lowerOrder_eq hV W Z hLower,?_⟩
  apply Lp.ext
  rw [hLower] at hQ
  exact hQ.trans hS.symm

theorem native_strict_sublevel_real_measure_le_closed {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ) :
    volume.real (ball z R ∩ {x | f x < k}) ≤ (volume.restrict (ball z R)).real {x | f x ≤ k} := by
  change (volume (ball z R ∩ {x | f x < k})).toReal ≤
    ((volume.restrict (ball z R)) {x | f x ≤ k}).toReal
  rw [Measure.restrict_apply' isOpen_ball.measurableSet]
  apply ENNReal.toReal_mono (((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne)
  apply measure_mono
  intro x hx
  have hfx : f x < k := hx.2
  exact ⟨le_of_lt hfx,hx.1⟩


end WeightedCalderon.CriticalRegularity
