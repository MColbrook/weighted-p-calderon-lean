module

public import CappedBoundaryBarrierJets
public import ApproximationCalculus

/-!
# Actual Frechet calculus of the defining-function barrier and capped operator

The gradient and Hessian below are computed from the literal exponential
barrier, and the weighted capped operator is the actual sum of coordinate
Frechet derivatives.  This identifies the previous jet algebra with the
real differential operator, with no supplied barrier-Hessian identity or
PDE sign certificate.  Geometry budgets and weak comparison are separate.
Author: Codex AI.  Reuse: Mathlib chain/product/Riesz
calculus and the project's proved actual coordinate divergence product
rule, all kernel checked.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def boundaryBarrierFunction (f ρ : E → ℝ) (A k : ℝ) (x : E) : ℝ :=
  f x+A*(1-Real.exp (-k*ρ x))

def boundaryBarrierSlopeField (ρ : E → ℝ) (A k : ℝ) (x : E) : ℝ :=
  A*k*Real.exp (-k*ρ x)

theorem hasFDerivAt_boundaryBarrierFunction (f ρ : E → ℝ) (A k : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hρ : DifferentiableAt ℝ ρ x) :
    HasFDerivAt (boundaryBarrierFunction f ρ A k)
      (fderiv ℝ f x+boundaryBarrierSlopeField ρ A k x • fderiv ℝ ρ x) x := by
  have hh := hf.hasFDerivAt.add
    ((((hρ.hasFDerivAt.const_mul (-k)).exp).const_sub 1).const_mul A)
  convert! hh using 1
  ext v
  simp only [boundaryBarrierSlopeField,add_apply,smul_apply,neg_apply,smul_eq_mul]
  ring

theorem gradient_boundaryBarrierFunction (f ρ : E → ℝ) (A k : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hρ : DifferentiableAt ℝ ρ x) :
    gradient (boundaryBarrierFunction f ρ A k) x=
      gradient f x+boundaryBarrierSlopeField ρ A k x • gradient ρ x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_add,map_smul,toDual_gradient,toDual_gradient,toDual_gradient]
  exact (hasFDerivAt_boundaryBarrierFunction f ρ A k x hf hρ).fderiv

theorem hasFDerivAt_boundaryBarrierSlopeField (ρ : E → ℝ) (A k : ℝ) (x : E)
    (hρ : DifferentiableAt ℝ ρ x) :
    HasFDerivAt (boundaryBarrierSlopeField ρ A k)
      ((-k*boundaryBarrierSlopeField ρ A k x) • fderiv ℝ ρ x) x := by
  have hh := ((hρ.hasFDerivAt.const_mul (-k)).exp).const_mul (A*k)
  convert! hh using 1
  ext v
  simp only [boundaryBarrierSlopeField,smul_apply,smul_eq_mul]
  ring

theorem gradient_contDiff_one_of_two (f : E → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  change ContDiff ℝ 1 (fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x))
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by norm_num))

theorem boundaryBarrierFunction_contDiff_two (f ρ : E → ℝ) (A k : ℝ)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ) :
    ContDiff ℝ 2 (boundaryBarrierFunction f ρ A k) := by
  unfold boundaryBarrierFunction
  fun_prop

theorem fderiv_gradient_boundaryBarrierFunction (f ρ : E → ℝ) (A k : ℝ)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ) (x : E) :
    fderiv ℝ (gradient (boundaryBarrierFunction f ρ A k)) x=
      fderiv ℝ (gradient f) x+boundaryBarrierSlopeField ρ A k x • fderiv ℝ (gradient ρ) x-
        (k*boundaryBarrierSlopeField ρ A k x) • cappedRankOne (gradient ρ x) := by
  have hdf := (gradient_contDiff_one_of_two f hf).differentiable (by norm_num)
  have hdρ := (gradient_contDiff_one_of_two ρ hρ).differentiable (by norm_num)
  have he : gradient (boundaryBarrierFunction f ρ A k)=
      fun y => gradient f y+boundaryBarrierSlopeField ρ A k y • gradient ρ y :=
    funext fun y => gradient_boundaryBarrierFunction f ρ A k y
      (hf.differentiable (by norm_num) y) (hρ.differentiable (by norm_num) y)
  rw [he]
  have hh := (hdf x).hasFDerivAt.add
    ((hasFDerivAt_boundaryBarrierSlopeField ρ A k x (hρ.differentiable (by norm_num) x)).smul
      (hdρ x).hasFDerivAt)
  convert! hh.fderiv using 1
  ext v
  simp only [add_apply,sub_apply,smul_apply,cappedRankOne,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have hv : fderiv ℝ ρ x v=⟪gradient ρ x,v⟫_ℝ := by rw [← toDual_gradient];rfl
  rw [hv]
  simp only [smul_smul,neg_mul,neg_smul,sub_eq_add_neg]
  abel

theorem gradient_exp_of_differentiableAt (b : E → ℝ) (x : E)
    (hb : DifferentiableAt ℝ b x) :
    gradient (fun y => Real.exp (b y)) x=Real.exp (b x) • gradient b x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul,toDual_gradient,toDual_gradient]
  exact hb.hasFDerivAt.exp.fderiv

theorem actual_weighted_capped_divergence_identity {n : ℕ}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (u b : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin n)) (hb : DifferentiableAt ℝ b x) :
    Profile.euclideanDivergence (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient u y)) x=
      Real.exp (b x)*cappedBarrierJetOperator p ε L (gradient b x) (gradient u x) (fderiv ℝ (gradient u) x) := by
  let F := fun y => cappedRegularizedFlux p 1 ε L (gradient u y)
  have hgrad := (gradient_contDiff_one_of_two u hu).differentiable (by norm_num)
  have hF := (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (gradient u x)).comp x (hgrad x).hasFDerivAt
  change HasFDerivAt F _ x at hF
  have htrace : Profile.euclideanDivergence F x=
      boundaryBarrierTrace (cappedRegularizedTensor p 1 ε L (gradient u x)) (fderiv ℝ (gradient u) x) := by
    unfold Profile.euclideanDivergence boundaryBarrierTrace
    apply Finset.sum_congr rfl
    intro i _
    rw [(Profile.hasFDerivAt_component F x hF.differentiableAt i).fderiv,hF.fderiv]
    simp only [ContinuousLinearMap.comp_apply,Profile.waveCoordinate_apply,
      EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,RCLike.conj_to_real,one_mul]
  rw [Profile.divergence_scalar_smul (fun y => Real.exp (b y)) F x hb.exp hF.differentiableAt,
    gradient_exp_of_differentiableAt b x hb,htrace]
  simp only [cappedBarrierJetOperator,real_inner_smul_left,F]
  rw [real_inner_comm (gradient b x)]
  ring

end WeightedCalderon.CriticalRegularity
