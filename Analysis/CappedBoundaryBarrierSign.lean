module

public import CappedBoundaryBarrierCalculus

/-!
# Actual regularization-uniform exponential defining-function supersolution

The literal weighted canonical capped divergence of the actual smooth
barrier has a strictly negative sign.  All slope and amplitude choices
are explicit functions of p, dimension and the genuine datum/geometry/
log-weight derivative budgets, chosen before epsilon and L.  This is a
classical differential-operator result.  Weak comparison and actual
boundary geometry/normal trace consequences are separate constructions.
Author: Codex AI.  Reuse: the proved actual relative
capped tensor estimates, Frechet gradient/Hessian/divergence calculus,
and Mathlib ordered real arithmetic.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem actual_capped_boundary_barrier_divergence_margin
    (p c F G B D R d0 : ℝ) (hp : 1 < p) (hc : 0 < c)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (f ρ b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) (hb : DifferentiableAt ℝ b x)
    (hρx : ρ x ≤ d0)
    (hdf : ‖gradient f x‖ ≤ D) (hdr : ‖gradient ρ x‖ ≤ R)
    (hfloor : c ≤ ‖gradient ρ x‖^2)
    (hdb : ‖gradient b x‖ ≤ B)
    (hHf : ‖fderiv ℝ (gradient f) x‖ ≤ F)
    (hHρ : ‖fderiv ℝ (gradient ρ) x‖ ≤ G)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    let k := boundaryBarrierSlope n p c G B R
    let A := boundaryBarrierAmplitude n p c F G B D R d0
    let v := boundaryBarrierFunction f ρ A k
    Profile.euclideanDivergence
      (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x ≤
        -(Real.exp (b x)*cappedGradientBase ε L (gradient v x)^((p-2)/2)) := by
  let k := boundaryBarrierSlope n p c G B R
  let A := boundaryBarrierAmplitude n p c F G B D R d0
  let v := boundaryBarrierFunction f ρ A k
  change Profile.euclideanDivergence
    (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x ≤
      -(Real.exp (b x)*cappedGradientBase ε L (gradient v x)^((p-2)/2))
  have hgr : gradient v x=gradient f x+boundaryBarrierSlopeField ρ A k x • gradient ρ x :=
    gradient_boundaryBarrierFunction f ρ A k x
      (hf.differentiable (by norm_num) x) (hρ.differentiable (by norm_num) x)
  have hH := fderiv_gradient_boundaryBarrierFunction f ρ A k hf hρ x
  have hj := actual_capped_barrier_jet_margin p c F G B D R d0 (ρ x) hp hc hF hG hB hD hR hρx
    ε L hε hL (gradient f x) (gradient ρ x) (gradient b x)
    (fderiv ℝ (gradient f) x) (fderiv ℝ (gradient ρ) x) hdf hdr hfloor hdb hHf hHρ
  change cappedBarrierJetOperator p ε L (gradient b x)
    (gradient f x+boundaryBarrierSlopeField ρ A k x • gradient ρ x)
    (fderiv ℝ (gradient f) x+boundaryBarrierSlopeField ρ A k x • fderiv ℝ (gradient ρ) x-
      (k*boundaryBarrierSlopeField ρ A k x) • cappedRankOne (gradient ρ x)) ≤ _ at hj
  rw [actual_weighted_capped_divergence_identity p ε L hε hL v b
    (boundaryBarrierFunction_contDiff_two f ρ A k hf hρ) x hb,hgr,hH]
  simpa only [boundaryBarrierSlopeField,k,A,mul_neg,neg_mul] using
    mul_le_mul_of_nonneg_left hj (Real.exp_pos (b x)).le

theorem actual_capped_boundary_barrier_strict_supersolution
    (p c F G B D R d0 : ℝ) (hp : 1 < p) (hc : 0 < c)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (f ρ b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) (hb : DifferentiableAt ℝ b x)
    (hρx : ρ x ≤ d0)
    (hdf : ‖gradient f x‖ ≤ D) (hdr : ‖gradient ρ x‖ ≤ R)
    (hfloor : c ≤ ‖gradient ρ x‖^2)
    (hdb : ‖gradient b x‖ ≤ B)
    (hHf : ‖fderiv ℝ (gradient f) x‖ ≤ F)
    (hHρ : ‖fderiv ℝ (gradient ρ) x‖ ≤ G)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    let k := boundaryBarrierSlope n p c G B R
    let A := boundaryBarrierAmplitude n p c F G B D R d0
    let v := boundaryBarrierFunction f ρ A k
    Profile.euclideanDivergence
      (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x < 0 := by
  have hm := actual_capped_boundary_barrier_divergence_margin p c F G B D R d0 hp hc
    hF hG hB hD hR f ρ b hf hρ x hb hρx hdf hdr hfloor hdb hHf hHρ ε L hε hL
  exact hm.trans_lt (neg_neg_of_pos (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL _) _)))

end WeightedCalderon.CriticalRegularity
