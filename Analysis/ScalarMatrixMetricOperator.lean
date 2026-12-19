module
public import ScalarMatrixCompactSupport
public import Proof.CalderonN.MetricDivergence
public import Proof.CalderonN.MetricCalculus
import Mathlib.Tactic

/-! Exact local matrix/metric test-operator density identity. The actual
volume factor and sign are retained and derived from the smooth SPD metric;
no operator equivalence certificate is assumed. New assembly:
Codex AI; OpenAICalderon BSD-3-Clause and
Mathlib/PDEAtlas Apache-2.0 coordinate calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem scalarMatrixNegativeDivergence_divergenceCoeff
    (U : Set (X n)) (hU : IsOpen U) (g : MetricField n) (hg : SmoothMetric U g)
    (phi : X n → ℝ) (hphi : ContDiffOn ℝ ∞ phi U)
    (x : X n) (hx : x ∈ U) :
    scalarMatrixNegativeDivergence (fun i j y => divergenceCoeff g y i j) phi x =
      chartVolume g x * (-laplace g phi x) := by
  have hd (i j : I n) : DifferentiableAt ℝ
      (fun y => divergenceCoeff g y i j * coordDeriv j phi y) x :=
    (((contDiffOn_divergenceCoeff hg i j).mul
      (contDiffOn_coordDeriv hphi hU j)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
  have hsum (i : I n) :
      coordDeriv i (fun y => ∑ j : I n,divergenceCoeff g y i j * coordDeriv j phi y) x =
      ∑ j : I n,coordDeriv i (fun y => divergenceCoeff g y i j * coordDeriv j phi y) x := by
    have hpd := PDE.partialDeriv_sum (n := n) Finset.univ
      (f := fun j (y : X n) => divergenceCoeff g y i j * coordDeriv j phi y)
      (x := x) (fun j _ => hd i j) i
    simpa only [PDE.partialDeriv,coordDeriv,axis] using! hpd
  have hVol := chartVolume_mul_laplace_eq_divergence hU hg hphi hx
  have hEq : (∑ i : I n, ∑ j : I n,
      coordDeriv i (fun y => divergenceCoeff g y i j * coordDeriv j phi y) x) =
      chartVolume g x * laplace g phi x := by
    rw [hVol]
    simp only [divergenceFlux,hsum]
  have hn := congrArg (fun t : ℝ => -t) hEq
  simpa only [scalarMatrixNegativeDivergence,PDE.partialDeriv,coordDeriv,axis,
    Finset.sum_neg_distrib,mul_neg] using hn

end WeightedCalderon.DistributionRegularity
