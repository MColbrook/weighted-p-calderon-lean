module
public import ChartPatchPhysicalGeometry

/-! Genuine closure-to-closed-halfspace transport for an ACTUAL operational
boundary atlas. The positive-side identity on the true chart source and real
continuity prove the closed-side inequality by closure order. No separately
supplied closure/side geometry certificate is an input.
Codex AI; attributed Mathlib closure continuity and
the project's actual atlas side identity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance {m : ℕ} : Fact (0 < m+1) := ⟨by omega⟩

theorem actual_atlas_chart_maps_closure_to_closed_upper
    {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    (A : Boundary.C1ExtensionAtlas (m+1) Ω) (j : Fin A.N)
    (hE : Continuous (fun x => A.chart j x)) :
    MapsTo (A.chart j) (closure Ω∩(A.chart j).source)
      {y | 0 ≤ y (Fin.last m)} := by
  intro x hx
  have hxT : x∈closure ((A.chart j).source∩Ω) :=
    (A.chart j).open_source.inter_closure ⟨hx.2,hx.1⟩
  have hCoord : Continuous (fun y => A.chart j y (Fin.last m)) :=
    (EuclideanSpace.proj (Fin.last m)).continuous.comp hE
  apply ContinuousWithinAt.closure_le hxT continuousWithinAt_const
    hCoord.continuousAt.continuousWithinAt
  intro y hy
  have hUp := (A.chart_mem_iff_upper j y hy.1).mp hy.2
  change 0 < A.chart j y (PDE.Common.lastIndex (n := m+1)) at hUp
  simpa [PDE.Common.lastIndex,Fin.last] using hUp.le

end WeightedCalderon.CriticalRegularity
