module

public import WeightedAdjointPositionBound
public import CappedChartRelativeTensor

/-! Literal position derivative of the actual weighted capped Piola flux.
The inverse-Jacobian weight, chart-gradient map and their actual first
Frechet jets appear explicitly. Derivative uniqueness identifies the
position restriction of the genuine joint derivative. No position
derivative certificate or transformed load is supplied.
Reuse attributed pinned PDEAtlas chart parameter regularity and actual
weighted-adjoint Frechet calculus. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter TopologicalSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false

def cappedChartWeight {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (b (E.symm y))*inverseChartJacobianWeight E y

theorem contDiffOn_cappedChartWeight {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ 1 b) :
    ContDiffOn ℝ 1 (cappedChartWeight E b) E.target := by
  exact ((hb.exp.comp (hEi.of_le (by norm_num))).contDiffOn).mul
    (contDiffOn_inverseChartJacobianWeight E hE hEi)

theorem capped_chart_joint_position_derivative {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (y z v : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target) :
    fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)=
      (fderiv ℝ (cappedChartWeight E b) y v) •
        (chartGradientMap E y).adjoint
          (cappedRegularizedFlux p 1 ε L (chartGradientMap E y z))+
      cappedChartWeight E b y •
        ((fderiv ℝ (chartGradientMap E) y v).adjoint
          (cappedRegularizedFlux p 1 ε L (chartGradientMap E y z))+
        (chartGradientMap E y).adjoint
          (cappedRegularizedTensor p 1 ε L (chartGradientMap E y z)
            ((fderiv ℝ (chartGradientMap E) y v) z))) := by
  have hT : ContDiffOn ℝ 1 (cappedUnshiftedChartFlux E p ε L b)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)) contDiff_const
      (fun x => Real.exp (b x)) (hb.exp.of_le (by simp))
  have ht := (hT.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds
    (show (y,z) ∈ E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) from ⟨hy,mem_univ _⟩))).differentiableAt
      (by simp)
  have hI : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) => (t,z))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) y := by
    convert! (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y) using 1
  have hc := ht.hasFDerivAt.comp y hI
  change HasFDerivAt (fun t => cappedUnshiftedChartFlux E p ε L b (t,z)) _ y at hc
  have hcomp : fderiv ℝ (fun t => cappedUnshiftedChartFlux E p ε L b (t,z)) y v=
      fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0) := by
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply]
  have hfun : (fun t => cappedUnshiftedChartFlux E p ε L b (t,z))=
      (fun t => cappedChartWeight E b t • (chartGradientMap E t).adjoint
        (cappedRegularizedFlux p 1 ε L (chartGradientMap E t z))) := by
    funext t
    simp only [cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,
      add_zero,cappedChartWeight,smul_smul]
  have hS := (contDiffOn_cappedChartWeight E (hE.of_le (by norm_num)) hEi b
    (hb.of_le (by simp))).contDiffAt (E.open_target.mem_nhds hy)
  have hM := contDiff_chartGradientMap E hE (hEi.of_le (by norm_num))
  have hJ := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (chartGradientMap E y z)
  rw [← hcomp,hfun]
  have hd := fderiv_weighted_adjoint_flux_position (cappedChartWeight E b) (chartGradientMap E)
    (cappedRegularizedFlux p 1 ε L) y z v (hS.differentiableAt (by simp))
      (hM.differentiable_one y) hJ.differentiableAt
  rw [hJ.fderiv] at hd
  exact hd

end WeightedCalderon.CriticalRegularity
