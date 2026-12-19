module
public import OperationalAtlasFrontierCover
public import AppendSmoothSideChartAtlas
/-! Actual smooth total boundary chart inside any prescribed open room.
The real source atlas is constructed from the domain. A genuine open
partial-homeomorphism restriction preserves both total smooth maps; the
chart is appended to the same operational atlas with its partition intact.
No chart or cover is supplied by the caller. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_actual_smooth_boundary_chart_inside_open_room {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (B : Set (Space (m+1))) (hB : IsOpen B) (hPB : P ∈ B) :
    ∃ (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (j : Fin A.N),
      P ∈ (A.chart j).source ∧ (A.chart j).source ⊆ B ∧
      ContDiff ℝ ∞ (fun x => A.chart j x) ∧
      ContDiff ℝ ∞ (fun y => (A.chart j).symm y) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨A0,hSmooth,hSmoothInv⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  obtain ⟨i,hPi⟩ := actual_operational_atlas_frontier_covered_by_chart_sources A0 P hP
  let e := A0.chart i
  let E := e.restrOpen B hB
  have hEP : P ∈ E.source := ⟨hPi,hPB⟩
  have hEs : E.source ⊆ B := fun _ hx => hx.2
  have hE : ContDiff ℝ ∞ (fun x => E x) := hSmooth i
  have hEi : ContDiff ℝ ∞ (fun y => E.symm y) := hSmoothInv i
  have hSide : ∀ x ∈ E.source,
      x ∈ (D.carrier : Set (Space (m+1))) ↔ E x ∈ HalfSpace.upper (m+1) := by
    intro x hx
    exact A0.chart_mem_iff_upper i x hx.1
  have hTarget : Bornology.IsBounded E.target := by
    apply (A0.chart_target_bounded i).subset
    intro y hy
    exact hy.1
  obtain ⟨A,j,ι,_,hChart,_,_,_⟩ :=
    exists_actual_atlas_with_appended_smooth_side_chart A0 E hE hEi hSide hTarget
  refine ⟨A,j,?_,?_,?_,?_⟩
  all_goals rw [hChart]
  · exact hEP
  · exact hEs
  · exact hE
  · exact hEi

end WeightedCalderon.CriticalRegularity
