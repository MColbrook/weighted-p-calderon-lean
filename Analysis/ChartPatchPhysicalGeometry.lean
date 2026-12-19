module
public import SourceActualAmbientChartScalarExtension

/-! Genuine fixed physical ball room and literal zero normal coordinate at
EVERY true frontier point in an actual side chart. The room is chosen from
the real chart inverse / continuity, before any PDE state. The frontier
identity follows from the true side equivalence and closure order, never
from a fixed-centre normal assertion.
Codex AI; Mathlib local-homeomorphism and closure
continuity results reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_physical_closed_ball_chart_room
    {n : ℕ} (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)))
    (hE : Continuous (fun x => E x))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ E.target)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ,0 < δ ∧ closedBall (E.symm P) δ ⊆ E.source ∧
      MapsTo E (closedBall (E.symm P) δ) (ball P r) := by
  let W := E.source ∩ E ⁻¹' ball P r
  have hW : IsOpen W := E.open_source.inter (isOpen_ball.preimage hE)
  have hxW : E.symm P ∈ W := by
    refine ⟨E.map_target hP,?_⟩
    change E (E.symm P) ∈ ball P r
    rw [E.right_inv hP]
    exact mem_ball_self hr
  obtain ⟨ρ,hρ,hρW⟩ := Metric.eventually_nhds_iff.mp (hW.mem_nhds hxW)
  refine ⟨ρ/2,by positivity,?_,?_⟩
  · intro x hx
    exact (hρW (by
      have hd : dist x (E.symm P) ≤ ρ/2 := hx
      linarith only [hd,hρ])).1
  · intro x hx
    exact (hρW (by
      have hd : dist x (E.symm P) ≤ ρ/2 := hx
      linarith only [hd,hρ])).2

theorem actual_chart_normal_coordinate_zero_on_frontier
    {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m+1)))) (hΩ : IsOpen Ω)
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : Continuous (fun x => E x))
    (hSide : ∀ x ∈ E.source,x ∈ Ω ↔ 0 < E x (Fin.last m)) :
    ∀ x ∈ frontier Ω ∩ E.source,E x (Fin.last m) = 0 := by
  intro x hx
  have hxCl : x ∈ closure Ω := hx.1.1
  have hxNot : x ∉ Ω := by
    have hh : x ∉ interior Ω := hx.1.2
    simpa only [hΩ.interior_eq] using hh
  have hLe : E x (Fin.last m) ≤ 0 :=
    le_of_not_gt (fun hh => hxNot ((hSide x hx.2).mpr hh))
  have hxT : x ∈ closure (E.source ∩ Ω) :=
    E.open_source.inter_closure ⟨hx.2,hxCl⟩
  have hCoord : Continuous (fun y => E y (Fin.last m)) :=
    (EuclideanSpace.proj (Fin.last m)).continuous.comp hE
  have hGe : 0 ≤ E x (Fin.last m) := by
    apply ContinuousWithinAt.closure_le hxT continuousWithinAt_const
      hCoord.continuousAt.continuousWithinAt
    intro y hy
    exact (hSide y hy.1).mp hy.2 |>.le
  exact le_antisymm hLe hGe

end WeightedCalderon.CriticalRegularity
