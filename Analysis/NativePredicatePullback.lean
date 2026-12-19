module

public import NativeBallPullback

/-!
# Actual affine Jacobian for measurable scalar predicates

The scalar representatives need only agree on the genuinely tested ball;
they may come from graphs defined on a larger ball. The exact measure
pushforward gives the inverse a^n factor for any measurable scalar level
predicate, including closed lower sets. Reuse: pinned PDEAtlas actual
ballHomeomorph and map_ball_volume_mul; no PDE or measure certificate.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem native_scaledBall_predicate_real_measure {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (P : ℝ → Prop)
    (hP : MeasurableSet {t | P t}) (hf : Measurable f)
    (hrep : g =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      fun y => f (ballHomeomorph z ha y)) :
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)).real {y | P (g y)} =
      (a^n)⁻¹*(volume.restrict (ball z (a*r))).real {x | P (f x)} := by
  let E := {x | P (f x)}
  have hE : MeasurableSet E := hf hP
  have hset : {y | P (g y)} =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)]
      (ballHomeomorph z ha) ⁻¹' E := by
    filter_upwards [hrep] with y hy
    simp only [mem_setOf_eq,mem_preimage,E,hy]
  have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ E)
    (map_ball_volume_mul z ha r)
  rw [Measure.map_apply (ballHomeomorph z ha).measurable hE,Measure.smul_apply,smul_eq_mul] at hm
  have hre := congrArg ENNReal.toReal ((measure_congr hset).trans hm)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le n))] at hre
  exact hre


end WeightedCalderon.CriticalRegularity
