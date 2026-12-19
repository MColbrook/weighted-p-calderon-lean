module
public import ActualClassicalShiftedSourceSmooth
public import ActualSmoothCenteredChartFlux
public import ActualClassicalChartGradientIdentity
/-! Literal smooth joint chart source in the ACTUAL shifted gradient state.
The inverse volume density, original physical source and inverse-gradient
reconstruction are retained exactly. Smoothness holds on the genuine chart
target times all gradient states; the source reading on the cutoff core is
proved by the real chain rule, not assumed. Attributed project/PDEAtlas chart
Jacobian, Riesz and original source proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open PDE.Analysis.Operator
open scoped ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def actualShiftedChartSourceJoint
    (E : OpenPartialHomeomorph X X) (J : X → X) (b d : X → ℝ) (q : X × X) : ℝ :=
  inverseChartJacobianWeight E q.1*
    actualClassicalShiftedSource J b d
      (E.symm q.1,chartGradientMap E q.1 q.2+gradient d (E.symm q.1))

theorem actual_shifted_chart_source_joint_smooth_on_target
    (E : OpenPartialHomeomorph X X) (hE : ContDiff ℝ ∞ (fun x => E x))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J : X → X) (b d : X → ℝ) (hJ : ContDiff ℝ ∞ J)
    (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) :
    ContDiffOn ℝ ∞ (actualShiftedChartSourceJoint E J b d)
      (E.target ×ˢ (univ : Set X)) := by
  have hJac : ContDiffOn ℝ ∞ (inverseChartJacobianWeight E) E.target := by
    apply contDiffOn_infty.mpr
    intro k
    exact contDiffOn_inverseChartJacobianWeight_of_succ_of_contDiff_one E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) (hEi.of_le (by simp))
  have hT : ContDiff ℝ ∞ (chartGradientMap E) := by
    change ContDiff ℝ ∞ (fun y => (fderiv ℝ (fun x => E x) (E.symm y)).adjoint)
    exact ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.comp
      ((hE.fderiv_right (m := ∞) (by simp)).comp hEi)
  have hDatum : ContDiff ℝ ∞ (gradient d) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hd.fderiv_right (m := ∞) (by simp))
  have hPos : ContDiff ℝ ∞ (fun q : X × X => E.symm q.1) := hEi.comp contDiff_fst
  have hState : ContDiff ℝ ∞ (fun q : X × X =>
      chartGradientMap E q.1 q.2+gradient d (E.symm q.1)) :=
    ((hT.comp contDiff_fst).clm_apply contDiff_snd).add (hDatum.comp hPos)
  have hSource : ContDiff ℝ ∞ (fun q : X × X =>
      actualClassicalShiftedSource J b d
        (E.symm q.1,chartGradientMap E q.1 q.2+gradient d (E.symm q.1))) :=
    (actual_classical_shifted_source_smooth J b d hJ hb hd).comp (hPos.prodMk hState)
  have hJacJoint : ContDiffOn ℝ ∞ (fun q : X × X => inverseChartJacobianWeight E q.1)
      (E.target ×ˢ (univ : Set X)) :=
    hJac.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  exact hJacJoint.mul hSource.contDiffOn

theorem actual_shifted_chart_source_joint_on_classical_cutoff_core
    (E : OpenPartialHomeomorph X X) (hE : ContDiff ℝ 1 (fun x => E x))
    (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (J : X → X) (b d F : X → ℝ) (hF : ContDiff ℝ 1 F) (hd : ContDiff ℝ 1 d)
    (η : X → ℝ) (y : X) (hy : y ∈ E.target) (hCore : η =ᶠ[𝓝 y] 1) :
    actualShiftedChartSourceJoint E J b d
      (y,gradient (fun z => η z*(F (E.symm z)-d (E.symm z))) y)=
      inverseChartJacobianWeight E y*
        actualClassicalShiftedSource J b d (E.symm y,gradient F (E.symm y)) := by
  unfold actualShiftedChartSourceJoint
  rw [actual_classical_shifted_chart_gradient_on_cutoff_core E hE hEi F d hF hd η y hy hCore]

end WeightedCalderon.CriticalRegularity
