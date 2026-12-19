module
public import PhysicalBoundaryNormalCoordinates

/-! One genuine smooth SOURCE atlas gives physical boundary-normal charts
for EVERY smooth SPD metric. The atlas and its boundary coverage are
constructed from the actual source domain before the metric is chosen.
Thus two metrics have the same tangential face parametrization, while
their actual normal extensions may differ. No matched metric jets,
isometry, native DirichletData, manifold model of the whole closure or
PDE boundary regularity certificate is supplied.
New Codex AI assembly, retaining the attributed
actual graph-atlas and geodesic/SPD foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance sourcePhysicalNormalDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_source_physical_normal_coordinates
    (D : SmoothBoundedDomain (m+1)) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (g : CalderonN.MetricField (m+1)),CalderonN.SmoothMetric univ g →
        ∃ Φ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
          (B.chart i) P∈Φ.source ∧ Φ ((B.chart i) P)=P ∧ P∈Φ.target ∧
          Φ.target ⊆ (B.chart i).source ∧
          ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
          CalderonN.SmoothMetric Φ.source (CalderonN.pullbackMetric g Φ) ∧
          CalderonPatch.HasNormalMetricBlock (Fin.last m) (CalderonN.pullbackMetric g Φ) Φ.source ∧
          (∀ x∈Φ.source,Φ x∈(D.carrier : Set (Space (m+1))) ↔ 0<x (Fin.last m)) ∧
          EqOn Φ (fun x => (B.chart i).symm x) (Φ.source ∩ {x | x (Fin.last m)=0}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B,he,hs⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  refine ⟨B,he,hs,?_,?_⟩
  · intro P hP
    exact exists_chart_source_of_mem_frontier hP
  · intro i P hPs hPb g hg
    exact exists_physical_boundary_normal_coordinates i (he i) (hs i) g hg P hPs hPb

end WeightedCalderon.GreenSource
