module

public import JointFluxCentering
public import CappedJacobianCoefficients
public import NoncriticalTensorSmoothness
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Parameters

/-! Actual weighted capped Piola flux as a joint position/state map.
The displayed flux uses the TRUE chart gradient map and absolute inverse
Jacobian weight, the physical smooth datum gradient and exp(b). Its C1
regularity is proved on the actual chart target; the absolute determinant
is differentiated only where the genuine chart inverse is nonsingular.
True compact joint localization constructs a global C1 Lipschitz map
fixing zero, agreeing near the chosen physical window/state ball after
subtracting ONE CONSTANT vector. All Frechet derivatives agree on the
open state ball. No autonomous chart PDE, global smooth extension,
Lipschitz constant, coefficient budget or weak-solution certificate is
supplied. Weak Piola/testing and uniform bounds remain separate.
Reuse pinned Apache-2.0 PDEAtlas chart parameter regularity and literal
pullbackFlux; attributed actual capped smoothness, smooth gradient and
compact localization. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

def chartDatumFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w (E.symm yz.1) • chartFlux E (fun q => J (q+g (E.symm yz.1))) yz.1 yz.2

theorem contDiffOn_chartDatumFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 1 J) (hg : ContDiff ℝ 1 g)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ 1 w) :
    ContDiffOn ℝ 1 (chartDatumFlux E J g w)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hM := contDiff_chartGradientMap E hE (hEi.of_le (by norm_num))
  have hG : ContDiff ℝ 1 (fun y => g (E.symm y)) := hg.comp (hEi.of_le (by norm_num))
  have hF : ContDiff ℝ 1 (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) =>
      J (chartGradientMap E yz.1 yz.2+g (E.symm yz.1))) :=
    hJ.comp (((hM.comp contDiff_fst).clm_apply contDiff_snd).add (hG.comp contDiff_fst))
  let adj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv
  have hAdjM : ContDiff ℝ 1 (fun y => (chartGradientMap E y).adjoint) := by
    change ContDiff ℝ 1 (fun y => adj (chartGradientMap E y))
    exact adj.contDiff.comp hM
  have hA : ContDiff ℝ 1 (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) =>
      (chartGradientMap E yz.1).adjoint
        (J (chartGradientMap E yz.1 yz.2+g (E.symm yz.1)))) :=
    (hAdjM.comp contDiff_fst).clm_apply hF
  have hW : ContDiffOn ℝ 1
      (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) => inverseChartJacobianWeight E yz.1)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiffOn_inverseChartJacobianWeight E (hE.of_le (by norm_num)) hEi).comp
      contDiff_fst.contDiffOn (fun yz hy => hy.1)
  have hwE : ContDiff ℝ 1
      (fun yz : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) => w (E.symm yz.1)) :=
    (hw.comp (hEi.of_le (by norm_num))).comp contDiff_fst
  exact hwE.contDiffOn.smul (hW.smul hA.contDiffOn)

def cappedChartDatumFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b f0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  chartDatumFlux E (cappedRegularizedFlux p 1 ε L) (gradient f0) (fun x => Real.exp (b x))

theorem exists_actual_capped_chart_joint_localization {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hf0 : ContDiff ℝ ∞ f0)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKE : K ⊆ E.target) (R : ℝ) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (C : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ E.target ∧ ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
      LipschitzWith C J ∧ J 0=0 ∧
      (∀ y ∈ V,∀ z : EuclideanSpace ℝ (Fin n),‖z‖ ≤ R →
        J (y,z)=cappedChartDatumFlux E p ε L b f0 (y,z)-cappedChartDatumFlux E p ε L b f0 (0,0)) ∧
      (∀ y ∈ V,∀ z : EuclideanSpace ℝ (Fin n),‖z‖ < R →
        fderiv ℝ J (y,z)=fderiv ℝ (cappedChartDatumFlux E p ε L b f0) (y,z)) := by
  have hgrad : ContDiff ℝ 1 (gradient f0) := by
    have hg := NonlinearRegularity.gradient_contDiffOn_infty univ isOpen_univ f0 hf0.contDiffOn
    simpa only [contDiffOn_univ] using hg.of_le (by simp)
  exact exists_actual_centered_joint_flux_localization K E.target hK E.open_target hKE
    (cappedChartDatumFlux E p ε L b f0)
    (contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (gradient f0)
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)) hgrad
      (fun x => Real.exp (b x)) (hb.exp.of_le (by simp))) R

end WeightedCalderon.CriticalRegularity
