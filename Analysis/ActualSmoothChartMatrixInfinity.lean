module
public import PDE.Elliptic.Regularity.Boundary.ChartCoefficientRegularity
import Mathlib.Tactic
/-! The literal matrix of globally smooth physical/chart data is genuinely
smooth on the ONE actual chart target. Every finite-order theorem holds
on that SAME target, so infinity follows without inferring a fixed smooth
room from infinity at only one point. Codex AI; PDEAtlas finite chart
coefficient regularity and Mathlib infinity equivalence reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_smooth_chart_flattened_matrix_infty
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => A.chart a x))
    (hei : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (C : EuclideanSpace ℝ (Fin n)→Fin n→Fin n→ℝ)
    (hC : ∀ r s,ContDiff ℝ ∞ (fun x => C x r s)) (i j : Fin n) :
    ContDiffOn ℝ ∞
      (fun y => flattenedPrincipalCoefficientAt (A.chart a) C y i j)
      (A.chart a).target := by
  rw [contDiffOn_infty]
  intro r
  exact contDiffOn_flattenedPrincipalCoefficientAt_of_chartRegularity A C
    (fun k l => (hC k l).of_le (by simp)) a
    (he.of_le (by simp)) (hei.of_le (by simp)) i j
end WeightedCalderon.CriticalRegularity
