module
public import ActualChartGradientGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
/-! True pointwise classical gradient cancellation in the actual smooth partial
chart, including the whole boundary face. This uses the actual inverse germ,
Frechet chain rule and adjoints. Smooth datum subtraction and a locally-one
cutoff then recover the original physical gradient exactly. No AE-to-pointwise
shortcut or gradient-identity certificate is assumed. Attributed Mathlib and
PDEAtlas chart/gradient definitions reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped InnerProductSpace Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem actual_classical_chartGradientMap_inverse_pullback {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target) :
    chartGradientMap E y (gradient (fun z => v (E.symm z)) y)=gradient v (E.symm y) := by
  let A := fderiv ℝ (fun x => E x) (E.symm y)
  let B := fderiv ℝ (fun z => E.symm z) y
  have hGerm : (fun x => E.symm (E x)) =ᶠ[𝓝 (E.symm y)] id := by
    filter_upwards [E.open_source.mem_nhds (E.map_target hy)] with x hx
    exact E.left_inv hx
  have hComp : HasFDerivAt (fun x => E.symm (E x)) (B.comp A) (E.symm y) := by
    have h := ((hEi.differentiable (by simp) (E (E.symm y))).hasFDerivAt).comp
      (E.symm y) ((hE.differentiable (by simp) (E.symm y)).hasFDerivAt)
    simpa only [E.right_inv hy,A,B] using! h
  have hId : HasFDerivAt id (B.comp A) (E.symm y) :=
    hComp.congr_of_eventuallyEq hGerm.symm
  have hInverse : B.comp A=ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    hId.unique (hasFDerivAt_id (E.symm y))
  have hChain : HasFDerivAt (fun z => v (E.symm z))
      ((fderiv ℝ v (E.symm y)).comp B) y :=
    ((hv.differentiable (by simp) (E.symm y)).hasFDerivAt).comp y
      ((hEi.differentiable (by simp) y).hasFDerivAt)
  have hGradient : gradient (fun z => v (E.symm z)) y =
      B.adjoint (gradient v (E.symm y)) := by
    apply ext_inner_right ℝ
    intro z
    calc
      ⟪gradient (fun z => v (E.symm z)) y,z⟫_ℝ =
          fderiv ℝ (fun z => v (E.symm z)) y z := inner_gradient_left
      _ = fderiv ℝ v (E.symm y) (B z) := by rw [hChain.fderiv]; rfl
      _ = ⟪gradient v (E.symm y),B z⟫_ℝ := inner_gradient_left.symm
      _ = ⟪B.adjoint (gradient v (E.symm y)),z⟫_ℝ :=
        (B.adjoint_inner_left z (gradient v (E.symm y))).symm
  change A.adjoint (gradient (fun z => v (E.symm z)) y)=_
  rw [hGradient]
  have hAdj : A.adjoint.comp B.adjoint=ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← ContinuousLinearMap.adjoint_comp,hInverse,ContinuousLinearMap.adjoint_id]
  change (A.adjoint.comp B.adjoint) (gradient v (E.symm y))=_
  rw [hAdj]
  rfl

theorem actual_classical_shifted_chart_gradient_on_cutoff_core {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (u f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ContDiff ℝ 1 u) (hf0 : ContDiff ℝ 1 f0)
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target)
    (hCore : η =ᶠ[𝓝 y] 1) :
    chartGradientMap E y (gradient (fun z => η z*(u (E.symm z)-f0 (E.symm z))) y)+
      gradient f0 (E.symm y)=gradient u (E.symm y) := by
  have hGerm : (fun z => η z*(u (E.symm z)-f0 (E.symm z))) =ᶠ[𝓝 y]
      (fun z => (u-f0) (E.symm z)) := by
    filter_upwards [hCore] with z hz
    simp only [hz,Pi.one_apply,one_mul,Pi.sub_apply]
  rw [hGerm.gradient_eq,
    actual_classical_chartGradientMap_inverse_pullback E hE hEi (u-f0) (hu.sub hf0) y hy]
  have hSub : gradient (u-f0) (E.symm y)=gradient u (E.symm y)-gradient f0 (E.symm y) := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (u-f0) (E.symm y))=_
    rw [fderiv_sub (hu.differentiable (by simp) (E.symm y))
      (hf0.differentiable (by simp) (E.symm y)),map_sub]
    rfl
  rw [hSub]
  abel

end WeightedCalderon.CriticalRegularity
