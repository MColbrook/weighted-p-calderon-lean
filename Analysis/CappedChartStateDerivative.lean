module

public import JointFluxCoefficientRows
public import CappedUnshiftedChartFlux

/-! Literal state derivative of the TRUE weighted capped chart flux.
The derivative is the actual inverse-Jacobian-weighted adjoint transform
of the genuine rational capped tensor. Both the joint derivative and
the fixed-position derivative are obtained by actual Frechet calculus;
their uniqueness identifies the state restriction on the true target.
No transformed tensor or partial-derivative certificate is supplied.
This is a derivative identity, not an ellipticity/regularity estimate.
Reuse attributed true chart C1 calculus, native capped Frechet derivative
and Mathlib genuine product/linear chain rules. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter TopologicalSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

def cappedChartStateTensor {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y) •
    (chartGradientMap E y).adjoint.comp
      ((cappedRegularizedTensor p 1 ε L (chartGradientMap E y z)).comp (chartGradientMap E y))

theorem hasFDerivAt_capped_chart_fixed_position {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun t => cappedUnshiftedChartFlux E p ε L b (y,t))
      (cappedChartStateTensor E p ε L b y z) z := by
  let M := chartGradientMap E y
  have hd := ((M.adjoint.hasFDerivAt.comp z
    ((hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL (M z)).comp z M.hasFDerivAt)).const_smul
      (inverseChartJacobianWeight E y)).const_smul (Real.exp (b (E.symm y)))
  simpa only [M,cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,add_zero,
    cappedChartStateTensor,smul_smul,ContinuousLinearMap.comp_smul] using! hd

theorem capped_chart_joint_state_derivative {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (y z v : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target) :
    fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (0,v)=
      cappedChartStateTensor E p ε L b y z v := by
  have hT : ContDiffOn ℝ 1 (cappedUnshiftedChartFlux E p ε L b)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)) contDiff_const
      (fun x => Real.exp (b x)) (hb.exp.of_le (by simp))
  have ht := (hT.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds
    (show (y,z) ∈ E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) from ⟨hy,mem_univ _⟩))).differentiableAt
      (by simp)
  have hI : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) => (y,t))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) z := by
    convert! (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z) using 1
  have hc := ht.hasFDerivAt.comp z hI
  change HasFDerivAt (fun t => cappedUnshiftedChartFlux E p ε L b (y,t)) _ z at hc
  have heq := hc.unique (hasFDerivAt_capped_chart_fixed_position E p ε L hε hL b y z)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using
    congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v) heq

theorem capped_chart_joint_state_entry {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (y z : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target) (i j : Fin n) :
    jointFluxStateEntry (cappedUnshiftedChartFlux E p ε L b) (y,z) i j=
      (cappedChartStateTensor E p ε L b y z (EuclideanSpace.single j (1 : ℝ))) i := by
  exact congrArg (fun t : EuclideanSpace ℝ (Fin n) => t i)
    (capped_chart_joint_state_derivative E hE hEi p ε L hε hL b hb y z _ hy)

end WeightedCalderon.CriticalRegularity
