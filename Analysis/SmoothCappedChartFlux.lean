module

public import SmoothJointFluxLocalization
public import CappedChartJointLocalization
public import CappedReferencePositionPrimitive

/-! Actual smooth chart flux on its TRUE target.
All finite regularity orders of the inverse Jacobian are discharged using
the pinned real nonsingular chart theorem. The genuine adjoint/gradient
and weighted nonlinear flux formulas then give joint C-infinity on the
target times the ENTIRE state space. These are construction witnesses;
no uniform bound on higher log-weight/chart jets is inferred.
Reuse PDEAtlas Team Apache-2.0 actual chart Jacobian regularity, pinned
5667695a5658fd715b2b0066e961f33fe056b258, and attributed actual capped flux.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem contDiff_infty_chartGradientMap {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y)) :
    ContDiff ℝ ∞ (chartGradientMap E) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fun x => E x)) := hE.fderiv_right (by simp)
  exact ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.comp (hd.comp hEi)

theorem contDiffOn_infty_inverseChartJacobianWeight {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y)) :
    ContDiffOn ℝ ∞ (inverseChartJacobianWeight E) E.target := by
  rw [contDiffOn_infty]
  intro q
  exact contDiffOn_inverseChartJacobianWeight_of_succ_of_contDiff_one E
    (hE.of_le (by simp)) (hEi.of_le (by simp)) (hEi.of_le (by simp))

theorem contDiffOn_infty_chartDatumFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (chartDatumFlux E J g w)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hM := contDiff_infty_chartGradientMap E hE hEi
  have hG : ContDiff ℝ ∞ (fun y => g (E.symm y)) := hg.comp (hEi.of_le (by norm_num))
  have hF : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) =>
      J (chartGradientMap E yz.1 yz.2+g (E.symm yz.1))) :=
    hJ.comp (((hM.comp contDiff_fst).clm_apply contDiff_snd).add (hG.comp contDiff_fst))
  let adj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv
  have hAdjM : ContDiff ℝ ∞ (fun y => (chartGradientMap E y).adjoint) := by
    change ContDiff ℝ ∞ (fun y => adj (chartGradientMap E y))
    exact adj.contDiff.comp hM
  have hA : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) =>
      (chartGradientMap E yz.1).adjoint
        (J (chartGradientMap E yz.1 yz.2+g (E.symm yz.1)))) :=
    (hAdjM.comp contDiff_fst).clm_apply hF
  have hW : ContDiffOn ℝ ∞
      (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) => inverseChartJacobianWeight E yz.1)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiffOn_infty_inverseChartJacobianWeight E hE hEi).comp
      contDiff_fst.contDiffOn (fun yz hy => hy.1)
  have hwE : ContDiff ℝ ∞
      (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) => w (E.symm yz.1)) :=
    (hw.comp (hEi.of_le (by norm_num))).comp contDiff_fst
  exact hwE.contDiffOn.smul (hW.smul hA.contDiffOn)

theorem contDiffOn_infty_cappedUnshiftedChartFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiffOn ℝ ∞ (cappedUnshiftedChartFlux E p ε L b)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
  contDiffOn_infty_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
    (cappedRegularizedFlux_contDiff p 1 ε L hε hL) contDiff_const
    (fun x => Real.exp (b x)) hb.exp

end WeightedCalderon.CriticalRegularity
