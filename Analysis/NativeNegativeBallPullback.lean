module

public import NativeBallPullback
public import NativePositiveMatrixEnergy

/-!
# Actual affine transport of native lower sets and matrix positivity

The true lower-set measure has the exact inverse dilation Jacobian.
Actual coefficient representatives transport a.e. symmetry, positive
semidefiniteness and ellipticity directly, without supplying a separate
uniform comparison-field upper norm premise. These genuine native
change-of-variable facts support the radius-uniform positivity branch.
Author: Codex AI; reuse pinned affine measure/AE
transport and the separately authored actual native matrix definitions.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_scaledBall_sublevel_real_measure {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hv : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => wkpBaseCoordinateCLM u (ballHomeomorph z ha y)) (k : ℝ) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | wkpBaseCoordinateCLM v y < k}) =
      (a^n)⁻¹*volume.real (ball z (a*r) ∩ {x | wkpBaseCoordinateCLM u x < k}) := by
  let E := {x | wkpBaseCoordinateCLM u x < k}
  have hE : MeasurableSet E := measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
  have hset : {y | wkpBaseCoordinateCLM v y < k} =ᵐ[domainMeasure n (ball 0 r)]
      (ballHomeomorph z ha) ⁻¹' E := by
    filter_upwards [hv] with y hy
    simp only [mem_setOf_eq,mem_preimage,E,hy]
  have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ E)
    (map_ball_volume_mul z ha r)
  rw [Measure.map_apply (ballHomeomorph z ha).measurable hE,Measure.smul_apply,smul_eq_mul] at hm
  have hre := congrArg ENNReal.toReal ((measure_congr hset).trans hm)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le n))] at hre
  change (domainMeasure n (ball 0 r)).real {y | wkpBaseCoordinateCLM v y < k} =
    (a^n)⁻¹*(domainMeasure n (ball z (a*r))).real {x | wkpBaseCoordinateCLM u x < k} at hre
  change ((volume.restrict (ball 0 r)) _).toReal = _ at hre
  rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hre
  change _ = (a^n)⁻¹*((volume.restrict (ball z (a*r))) _).toReal at hre
  rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hre
  change (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | wkpBaseCoordinateCLM v y < k})).toReal =
    (a^n)⁻¹*(volume (ball z (a*r) ∩ {x | wkpBaseCoordinateCLM u x < k})).toReal
  simpa only [inter_comm] using hre

theorem native_scaledBall_matrix_symmetric_positive {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (hs : AESymmetricCoefficient A) (hp : AEPositiveSemidefiniteCoefficient A)
    (P : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hP : ∀ i j, (P i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y)) :
    AESymmetricCoefficient P ∧ AEPositiveSemidefiniteCoefficient P := by
  constructor
  · intro i j
    have hcomp := (ae_comp_ballHomeomorph_iff z ha r _).mpr (hs i j)
    filter_upwards [hP i j,hP j i,hcomp] with y hy hzy hxy
    exact hy.trans (hxy.trans hzy.symm)
  · have hpos : ∀ᵐ x ∂volume.restrict (ball z (a*r)), ∀ ξ : Fin n → ℝ,
        0 ≤ ∑ i,∑ j,A i j x*ξ j*ξ i := hp
    have hcomp := (ae_comp_ballHomeomorph_iff z ha r _).mpr hpos
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP i)),hcomp] with y hy hxy
    intro ξ
    simpa only [hy] using hxy ξ

theorem native_scaledBall_matrix_elliptic {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r))) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (P : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hP : ∀ i j, (P i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y)) : AEUniformlyElliptic P α := by
  refine ⟨hA.1,?_⟩
  have hcomp := (ae_comp_ballHomeomorph_iff z ha r _).mpr hA.2
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP i)),hcomp] with y hy hxy
  intro ξ
  simpa only [hy] using hxy ξ


end WeightedCalderon.CriticalRegularity
