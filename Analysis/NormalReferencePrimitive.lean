module

public import ParametricC1
public import CappedChartJointPrimitive

/-! Actual C1 normal-reference flux primitives and their full Frechet rows.
The primitive is an actual interval integral. Its state row is the actual
reference flux and its position row is the integral of the genuine position
derivative. Every identity follows from C1 calculus and the real FTC.
No derivative, primitive, trace or weak-test certificate is supplied.
Attribution: pinned Mathlib FTC and root's parameter-integral construction;
new reference composition Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

def normalReferenceFlux {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (ys : EuclideanSpace ℝ (Fin n)×ℝ) : EuclideanSpace ℝ (Fin n) :=
  F (ys.1,r ys.1+ys.2 • EuclideanSpace.single k 1)

theorem contDiff_one_normalReferenceFlux {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ 1 r) (k : Fin n) :
    ContDiff ℝ 1 (normalReferenceFlux F r k) := by
  exact hF.comp (contDiff_fst.prodMk
    ((hr.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))

theorem fderiv_normalReferenceFlux_position {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ 1 r) (k : Fin n)
    (y v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fderiv ℝ (normalReferenceFlux F r k) (y,t) (v,0)=
      fderiv ℝ F (y,r y+t • EuclideanSpace.single k 1) (v,fderiv ℝ r y v) := by
  have hG := contDiff_one_normalReferenceFlux F hF r hr k
  have hpair : HasFDerivAt (fun yy : EuclideanSpace ℝ (Fin n) => (yy,t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y := by
    simpa using ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
      (x := y)).add_const (0,t)
  have hs1 := (hG.differentiable_one (y,t)).hasFDerivAt.comp y hpair
  have hmap := (hasFDerivAt_id y).prodMk
    ((hr.differentiable_one y).hasFDerivAt.add_const (t • EuclideanSpace.single k 1))
  have hs2 := (hF.differentiable_one (y,r y+t • EuclideanSpace.single k 1)).hasFDerivAt.comp y hmap
  have hh := congrArg (fun L : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) => L v)
    (hs1.unique hs2)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply] using hh

def normalReferencePrimitive {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (ys : EuclideanSpace ℝ (Fin n)×ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ t in (0 : ℝ)..ys.2,G (ys.1,t)

theorem contDiff_one_normalReferencePrimitive {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (normalReferencePrimitive G) :=
  WeightedCalderon.Parametric.contDiff_one_primitive G hG

theorem fderiv_normalReferencePrimitive_position {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) (y v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    fderiv ℝ (normalReferencePrimitive G) (y,s) (v,0)=
      ∫ t in (0 : ℝ)..s,fderiv ℝ G (y,t) (v,0) := by
  have hP := contDiff_one_normalReferencePrimitive G hG
  have hpair : HasFDerivAt (fun yy : EuclideanSpace ℝ (Fin n) => (yy,s))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y := by
    simpa using ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
      (x := y)).add_const (0,s)
  have hs1 := (hP.differentiable_one (y,s)).hasFDerivAt.comp y hpair
  have hs2 := WeightedCalderon.Parametric.hasFDerivAt_intervalIntegral_C1 G hG 0 s y
  have hh := congrArg (fun L : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) => L v)
    (hs1.unique hs2)
  have hD : Continuous (WeightedCalderon.Parametric.partialFirst G) :=
    (hG.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hI : IntervalIntegrable (fun t : ℝ => WeightedCalderon.Parametric.partialFirst G (y,t)) volume 0 s :=
    (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 s
  rw [ContinuousLinearMap.intervalIntegral_apply hI v] at hh
  simpa only [WeightedCalderon.Parametric.partialFirst,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using hh

theorem fderiv_normalReferencePrimitive_state {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    fderiv ℝ (normalReferencePrimitive G) (y,s) (0,1)=G (y,s) := by
  have hP := contDiff_one_normalReferencePrimitive G hG
  have hline : HasDerivAt (fun t : ℝ => (y,t)) (0,1) s := by
    simpa using (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have hs1 := (hP.differentiable_one (y,s)).hasFDerivAt.comp_hasDerivAt s hline
  have hc : Continuous (fun t : ℝ => G (y,t)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hs2 := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  exact hs1.unique hs2

end WeightedCalderon.CriticalRegularity
