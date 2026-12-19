module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import BoundaryZeroExtensionBall

/-! Actual supported whole-H1 states give genuine outer-ball H10 states.
The true weak graph is restricted to the outer ball. An actual smooth
cutoff equal to one on the support of its scalar base gives a constructed
H10 element; actual Sobolev base injectivity identifies the full H1 graph.
Thus no H10 or derivative-support certificate is an input. This permits
radius-correct local Sobolev estimates for genuine boundary truncations.
Author: Codex AI. Reuse: pinned PDEAtlas actual
ball cutoff, native graph restriction, cutoff H10 constructor and weak-
derivative base injectivity (Apache2.0); Mathlib AE identities. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Distributions

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem global_H1_restriction_mem_H10_of_base_zero_off_ball {n : ℕ}
    (P : Space n) (R : ℝ) (hR : 0<R)
    (Z : WkpSpaceOn n 1 2 (Set.univ : Set (Space n)))
    (hzero : ∀ᵐ x ∂volume,x∉ball P R → baseRepresentative Z x=0) :
    restrictCLM isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z∈
      (h10SubmoduleOn (n := n) (Ω := ball P (2*R))).toSubmodule := by
  obtain ⟨D0,hD0,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
    (n := n)
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut P R (2*R) hR (by linarith)
  let W : WkpSpaceOn n 1 2 (ball P (2*R)) :=
    restrictCLM isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z
  have he : cutoffCLM η W=W := by
    apply wkpBaseCoordinateCLM_injective isOpen_ball
    apply Lp.ext
    filter_upwards [cutoffCLM_base_apply_ae η W,
      restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z (baseIndex n 1),
      hzero.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hw hz
    change wkpBaseCoordinateCLM (cutoffCLM η W) x=wkpBaseCoordinateCLM W x
    have hx' : wkpBaseCoordinateCLM (cutoffCLM η W) x=η.toFun x*wkpBaseCoordinateCLM W x := hx
    have hw' : wkpBaseCoordinateCLM W x=baseRepresentative Z x := hw
    rw [hx']
    by_cases hball : x∈ball P R
    · have hηx : η.toFun x=1 := hone x (ball_subset_closedBall hball)
      rw [hηx,one_mul]
    · have hWzero : wkpBaseCoordinateCLM W x=0 := hw'.trans (hz hball)
      rw [hWzero,mul_zero]
  have hv : cutoffCLM η W∈(h10SubmoduleOn (n := n) (Ω := ball P (2*R))).toSubmodule :=
    (cutoffH1ToH10 isOpen_ball η hη W).property
  rw [he] at hv
  exact hv

 theorem exists_global_H1_outer_ball_H10 {n : ℕ}
    (P : Space n) (R : ℝ) (hR : 0<R)
    (Z : WkpSpaceOn n 1 2 (Set.univ : Set (Space n)))
    (hzero : ∀ᵐ x ∂volume,x∉ball P R → baseRepresentative Z x=0) :
    ∃ V : H¹₀(ball P (2*R)),
      (V : WkpSpaceOn n 1 2 (ball P (2*R)))=
        restrictCLM isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z ∧
      ∀ a : DerivIndex n 1,
        (wkpCoordinateCLM a (V : WkpSpaceOn n 1 2 (ball P (2*R))) : Space n → ℝ)
          =ᵐ[SobolevSpace.domainMeasure n (ball P (2*R))] wkpCoordinateCLM a Z := by
  let W := restrictCLM isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z
  let V : H¹₀(ball P (2*R)) :=
    ⟨W,global_H1_restriction_mem_H10_of_base_zero_off_ball P R hR Z hzero⟩
  refine ⟨V,rfl,?_⟩
  intro a
  exact restrictCLM_apply_ae isOpen_ball.measurableSet (subset_univ (ball P (2*R))) Z a

end WeightedCalderon.WeakProblem
