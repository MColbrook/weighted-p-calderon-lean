module
public import PhysicalChartNormalCoherence
import Mathlib.Tactic

/-! One actual intrinsic metric-unit inward normal on the entire genuine
frontier. It chooses a source chart, then the proved positive conormal relation
and unit-normal uniqueness identify it with EVERY chart at that point. The
shared endpoint is defined with this same normal and same physical flow, so
chart values agree at the SAME time. Continuity and a uniform globally
injective collar remain downstream. New Codex AI,
retaining attributed pinned PDEAtlas chart orientation and CalderonN metric
and geodesic definitions. No normal agreement or chart certificate is input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.Trace.C1
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0 < n)] [NeZero n] {Ω : Set (X n)}
variable [A : Boundary.C1ExtensionAtlas n Ω]

def sourceBoundaryMetricNormal (g : MetricField n) (x : frontier Ω) : X n :=
  physicalChartMetricNormal g (Classical.choose (exists_chart_source_of_mem_frontier x.property)) x

theorem sourceBoundaryMetricNormal_eq_chart
    (g : MetricField n) (x : frontier Ω) (hg : (g (x : X n)).PosDef)
    (i : Fin A.N) (hxi : (x : X n)∈(A.chart i).source) :
    sourceBoundaryMetricNormal g x=physicalChartMetricNormal g i x := by
  let j : Fin A.N := Classical.choose (exists_chart_source_of_mem_frontier x.property)
  have hxj : (x : X n)∈(A.chart j).source :=
    Classical.choose_spec (exists_chart_source_of_mem_frontier x.property)
  exact physical_chart_metric_normal_eq_on_overlap g j i hxj hxi x.property hg

theorem sourceBoundaryMetricNormal_unit
    (g : MetricField n) (hg : SmoothMetric univ g) (x : frontier Ω) :
    metricPair g x (sourceBoundaryMetricNormal g x) (sourceBoundaryMetricNormal g x)=1 := by
  let i : Fin A.N := Classical.choose (exists_chart_source_of_mem_frontier x.property)
  have hxi : (x : X n)∈(A.chart i).source :=
    Classical.choose_spec (exists_chart_source_of_mem_frontier x.property)
  rw [sourceBoundaryMetricNormal_eq_chart g x (hg.2 x (mem_univ x)) i hxi]
  exact (physical_chart_metric_normal_spec g i hxi (hg.2 x (mem_univ x))).1

def sourceBoundarySharedNormalEndpoint
    (F : GeodesicPhase n → ℝ → GeodesicPhase n) (g : MetricField n)
    (q : frontier Ω × ℝ) : X n :=
  geodesicEndpoint F ((0,(q.1 : X n)),q.2 • sourceBoundaryMetricNormal g q.1)

theorem sourceBoundarySharedNormalEndpoint_eq_chart
    (F : GeodesicPhase n → ℝ → GeodesicPhase n) (g : MetricField n)
    (x : frontier Ω) (hg : (g (x : X n)).PosDef)
    (i : Fin A.N) (hxi : (x : X n)∈(A.chart i).source) (t : ℝ) :
    sourceBoundarySharedNormalEndpoint F g (x,t)=
      geodesicEndpoint F ((0,(x : X n)),t • physicalChartMetricNormal g i x) := by
  unfold sourceBoundarySharedNormalEndpoint
  rw [sourceBoundaryMetricNormal_eq_chart g x hg i hxi]

end WeightedCalderon.GreenSource
