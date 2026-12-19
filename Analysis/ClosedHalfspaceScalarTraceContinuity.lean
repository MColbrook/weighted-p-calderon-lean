module
public import ActualUpperTraceLimit

/-! Actual scalar boundary limits construct a continuous closed-halfspace scalar
on a true open ball. The interior scalar is retained exactly and the face is
assigned the prescribed continuous datum. No continuity at a preassigned
arbitrary boundary representative is assumed.
Codex AI; Mathlib metric filter continuity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_continuous_closed_halfspace_scalar_from_trace_limits
    {m : ℕ} (vc f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : Continuous f)
    (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ)
    (hvc : ContinuousOn vc (ball P r ∩ HalfSpace.upper (m+1)))
    (hTrace : ∀ x ∈ ball P r,x (Fin.last m) = 0 →
      Tendsto vc (nhdsWithin x (HalfSpace.upper (m+1))) (nhds (f x))) :
    ∃ u : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      EqOn u vc (ball P r ∩ HalfSpace.upper (m+1)) ∧
      EqOn u f (ball P r ∩ {x | x (Fin.last m) = 0}) ∧
      ContinuousOn u (ball P r ∩ {x | 0 ≤ x (Fin.last m)}) := by
  classical
  let u := fun x => if x ∈ HalfSpace.upper (m+1) then vc x else f x
  refine ⟨u,?_,?_,?_⟩
  · intro x hx
    simp only [u,if_pos hx.2]
  · intro x hx
    have hn : x ∉ HalfSpace.upper (m+1) := by
      change ¬0 < x (Fin.last m)
      rw [hx.2]
      exact lt_irrefl 0
    simp only [u,if_neg hn]
  · intro x hx
    by_cases hxU : x ∈ HalfSpace.upper (m+1)
    · have he : u =ᶠ[nhds x] vc := by
        filter_upwards [(HalfSpace.isOpen_upper (m+1)).mem_nhds hxU] with y hy
        simp only [u,if_pos hy]
      have hvAt : ContinuousAt vc x :=
        hvc.continuousAt ((isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))).mem_nhds ⟨hx.1,hxU⟩)
      have huAt : ContinuousAt u x := by
        change Tendsto u (nhds x) (nhds (u x))
        rw [he.self_of_nhds]
        exact hvAt.congr' he.symm
      exact huAt.continuousWithinAt
    · have hNormal : x (Fin.last m) = 0 := by
        have hn : ¬0 < x (Fin.last m) := hxU
        exact le_antisymm (le_of_not_gt hn) hx.2
      have hT := hTrace x hx.1 hNormal
      change Tendsto u (nhdsWithin x (ball P r ∩ {x | 0 ≤ x (Fin.last m)})) (nhds (u x))
      rw [show u x = f x by simp only [u,if_neg hxU]]
      apply Metric.tendsto_nhdsWithin_nhds.2
      intro ε hε
      obtain ⟨δv,hδv,hvControl⟩ := Metric.tendsto_nhdsWithin_nhds.1 hT ε hε
      obtain ⟨δf,hδf,hfControl⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x)) ε hε
      refine ⟨min δv δf,lt_min hδv hδf,?_⟩
      intro y hy hyd
      by_cases hyU : y ∈ HalfSpace.upper (m+1)
      · simpa only [u,if_pos hyU] using hvControl hyU (hyd.trans_le (min_le_left _ _))
      · simpa only [u,if_neg hyU] using hfControl (hyd.trans_le (min_le_right _ _))

end WeightedCalderon.CriticalRegularity
