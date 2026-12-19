module
public import SmoothTotalNormalMetricChart
public import PhysicalNormalChartBoundary
/-! Restrict the ALREADY CONSTRUCTED genuine source normal chart to ANY
physical open neighborhood, retaining smooth total maps and the real
normal metric block. The actual inverse/side law derives zero height.
Codex AI; the independently reviewed source normal-chart and compact germ
construction is reused rather than reconstructed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_source_smooth_total_first_normal_chart_inside_open
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (P : X) (hPb : P∈frontier (D.carrier : Set X))
    (O : Set X) (hO : IsOpen O) (hPO : P∈O) :
    ∃ (E : OpenPartialHomeomorph X X) (q : X),
      q∈E.source ∧ E q=P ∧ P∈E.target ∧ E.target⊆O ∧
      q 0=0 ∧ Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      (∀ z∈E.source,E z∈(D.carrier : Set X) ↔ 0<z 0) ∧
      SmoothMetric E.source (pullbackMetric g E) ∧
      HasNormalMetricBlock 0 (pullbackMetric g E) E.source := by
  obtain ⟨E0,hP0,hBs,hBt,hE,hEi,hg0,hN0,hSide0⟩ :=
    exists_source_smooth_total_first_normal_chart D g hg P hPb
  let q := E0.symm P
  have hqE0 : q∈E0.source := E0.map_target hP0
  have hPoint : E0 q=P := E0.right_inv hP0
  have hqZero : q 0=0 :=
    physical_normal_chart_inverse_zero_on_frontier
      (D.carrier : Set X) D.carrier.isOpen E0 0 hSide0 P ⟨hP0,hPb⟩
  let E := (E0.symm.restrOpen O hO).symm
  have hSource : E.source=E0.source∩E0 ⁻¹' O := rfl
  have hTarget : E.target=E0.target∩O := rfl
  have hqE : q∈E.source := by
    rw [hSource]
    refine ⟨hqE0,?_⟩
    change E0 q∈O
    rw [hPoint]
    exact hPO
  have hEs : E.source⊆E0.source := fun x hx => (hSource ▸ hx).1
  refine ⟨E,q,hqE,hPoint,?_,?_,hqZero,hBs.subset hEs,?_,hE,hEi,?_,?_,?_⟩
  · rw [hTarget]
    exact ⟨hP0,hPO⟩
  · intro x hx
    exact (hTarget ▸ hx).2
  · exact hBt.subset (fun x hx => (hTarget ▸ hx).1)
  · intro z hz
    exact hSide0 z (hEs hz)
  · exact ⟨fun i j => (hg0.1 i j).mono hEs,fun x hx => hg0.2 x (hEs hx)⟩
  · intro x hx j
    exact hN0 x (hEs hx) j

end WeightedCalderon.GreenSource
