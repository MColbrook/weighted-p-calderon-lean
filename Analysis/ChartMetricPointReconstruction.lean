module
public import ChartMetricReconstruction
import Mathlib.Tactic

/-! Pointwise smoothness of actual physical metric entries from the genuine
coordinate metric entries. Inverse chart tensor reconstruction and its actual
Jacobian are proved, rather than identifying covariant coordinate entries
with raw physical matrix entries. Reuse: ChartMetricReconstruction and the
attributed local coordinate Jacobian and metric pullback calculus.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem contDiffAt_metric_entries_of_actual_chart_pullback
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (g : MetricField (m+1)) {x : Y} (hx : x ∈ e.source)
    (hB : ∀ i j,ContDiffAt ℝ ∞ (fun z => pullbackMetric g e z i j) x) :
    ∀ i j,ContDiffAt ℝ ∞ (fun z => g z i j) (e x) := by
  have hy : e x ∈ e.target := e.map_source hx
  have hInvAt : ContDiffAt ℝ ∞ e.symm (e x) :=
    hi.contDiffAt (e.open_target.mem_nhds hy)
  have hJ (i j : Fin (m+1)) :
      ContDiffOn ℝ ∞ (fun z => coordinateJacobian e.symm z i j) e.target := by
    simp only [coordinateJacobian,coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
      ((hi.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).clm_apply
        contDiffOn_const) (fun _ _ => mem_univ _)
  have hBack (i j : Fin (m+1)) :
      ContDiffAt ℝ ∞ (fun z => pullbackMetric g e (e.symm z) i j) (e x) := by
    have hAt : ContDiffAt ℝ ∞ (fun z => pullbackMetric g e z i j)
        (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hB i j
    exact hAt.comp (e x) hInvAt
  intro i j
  have hEntry : ContDiffAt ℝ ∞
      (fun z => pullbackMetric (pullbackMetric g e) e.symm z i j) (e x) := by
    simp only [pullbackMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ =>
      ((hJ b i).contDiffAt (e.open_target.mem_nhds hy)).mul
        (hBack b a)).mul ((hJ a j).contDiffAt (e.open_target.mem_nhds hy))
  have hGerm : (fun z => g z i j) =ᶠ[𝓝 (e x)]
      fun z => pullbackMetric (pullbackMetric g e) e.symm z i j := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (congrArg (fun M : Mat (m+1) => M i j)
      (pullbackMetric_chart_inverse_point e he hi g hz)).symm
  exact hEntry.congr_of_eventuallyEq hGerm

end WeightedCalderon.GreenSource
