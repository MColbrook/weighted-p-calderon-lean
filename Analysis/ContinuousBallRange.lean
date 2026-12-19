module

public import NativeGradientVectorRange
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Actual continuous ranges from almost-everywhere ball ranges

A continuous representative cannot violate an AE closed norm bound on
an open Euclidean ball. The positive part of its excess is a genuine
continuous function, AE equal to zero; Mathlib's open-positive-measure
uniqueness proves it vanishes everywhere on that ball. The two-point
oscillation estimate follows by the actual norm triangle inequality.
The capped source C1 constructor supplies the continuous representatives
when this helper is applied; it does not supply original gradient C1.
Author: Codex AI; reuse pinned Mathlib OpenPos.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem continuousOn_ball_norm_bound_of_ae {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (G : EuclideanSpace ℝ (Fin n) → F) (z : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (hG : ContinuousOn G (ball z R)) (c : F) (δ : ℝ)
    (hbound : ∀ᵐ x ∂volume.restrict (ball z R),‖G x-c‖ ≤ δ) :
    ∀ x ∈ ball z R,‖G x-c‖ ≤ δ := by
  let H (x : EuclideanSpace ℝ (Fin n)) := max (‖G x-c‖-δ) 0
  have hT : ContinuousOn (fun x => ‖G x-c‖-δ) (ball z R) :=
    ((hG.sub continuousOn_const).norm).sub continuousOn_const
  have hH : ContinuousOn H (ball z R) := hT.sup continuousOn_const
  have hAE : H =ᵐ[volume.restrict (ball z R)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hbound] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have heq := Measure.eqOn_open_of_ae_eq hAE isOpen_ball hH continuousOn_const
  intro x hx
  have hh : ‖G x-c‖-δ ≤ 0 := (le_max_left _ _).trans_eq (heq hx)
  linarith

theorem continuousOn_ball_oscillation_of_ae_range {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (G : EuclideanSpace ℝ (Fin n) → F) (z : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (hG : ContinuousOn G (ball z R)) (c : F) (δ : ℝ)
    (hbound : ∀ᵐ x ∂volume.restrict (ball z R),‖G x-c‖ ≤ δ) :
    ∀ x ∈ ball z R,∀ y ∈ ball z R,‖G x-G y‖ ≤ 2*δ := by
  have hb := continuousOn_ball_norm_bound_of_ae G z R hG c δ hbound
  intro x hx y hy
  calc
    ‖G x-G y‖ = ‖(G x-c)-(G y-c)‖ := congrArg norm (by abel)
    _ ≤ ‖G x-c‖+‖G y-c‖ := norm_sub_le _ _
    _ ≤ δ+δ := add_le_add (hb x hx) (hb y hy)
    _ = _ := by ring


end WeightedCalderon.CriticalRegularity
