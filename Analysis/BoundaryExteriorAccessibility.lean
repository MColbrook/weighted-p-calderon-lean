module

public import AccessibleUnion
public import GeometricBoundary

/-! Genuine smooth-boundary geometry supplies an exterior anchor near
every boundary point. Thus every regular preconnected component whose
closure meets a noncritical boundary point belongs to the actual
exterior-accessible union. The exterior-density and component connection
are conclusions derived from the genuine C1 graph boundary and actual
continuity; no accessibility or exterior-ball assumption is added.
New bridge: Codex AI. Reuse: the attributed actual defining
function-to-C1-graph theorem, Mathlib topology/continuous coordinates. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.Accessibility

open MeasureTheory Filter Set Metric
open WeightedCalderon.WeakProblem
open scoped Topology

variable {m : ℕ}

 theorem exists_exterior_in_open_of_boundary
    (D : SmoothBoundedDomain (m + 1)) (x : Space (m + 1))
    (hx : x ∈ frontier (D.carrier : Set (Space (m + 1))))
    (W : Set (Space (m + 1))) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ y ∈ W, y ∉ closure (D.carrier : Set (Space (m + 1))) := by
  letI : Fact (0 < m + 1) := ⟨Nat.succ_pos m⟩
  obtain ⟨e,g,hg,heq,hside⟩ := D.hasC1GraphBoundary x hx
  obtain ⟨U,hUsub,hU,hxU⟩ := _root_.mem_nhds_iff.mp hside
  have hpre : IsOpen (e.symm ⁻¹' (W ∩ U)) := (hW.inter hU).preimage e.symm.continuous
  have hxpre : e x ∈ e.symm ⁻¹' (W ∩ U) := by simpa only [mem_preimage, e.symm_apply_apply] using (show x ∈ W ∩ U from ⟨hxW,hxU⟩)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hpre.mem_nhds hxpre)
  let q := ((e x).1, (e x).2 - r/2)
  let y := e.symm q
  have hq : q ∈ ball (e x) r := by
    change dist ((e x).1,(e x).2-r/2) (e x) < r
    rw [Prod.dist_eq]
    simp only [dist_self, zero_max, Real.dist_eq]
    rw [show (e x).2 - r/2 - (e x).2 = -(r/2) by ring,
      abs_neg, abs_of_pos (half_pos hr)]
    rw [max_eq_right (half_pos hr).le]
    exact half_lt_self hr
  have hy : y ∈ W ∩ U := hball hq
  let F : Space (m + 1) → ℝ := fun z => (e z).2 - g (e z).1
  have hgY : ContinuousAt g (e y).1 := by
    simpa only [y,e.apply_symm_apply,q] using hg.continuousAt
  have hFY : ContinuousAt F y :=
    e.continuous.continuousAt.snd.sub
      (hgY.comp (f := fun z : Space (m + 1) => (e z).1) e.continuous.continuousAt.fst)
  have hFneg : F y < 0 := by
    dsimp only [F,y]
    rw [e.apply_symm_apply]
    change (e x).2-r/2-g (e x).1 < 0
    rw [heq]
    linarith
  have hneg : {z | F z < 0} ∈ 𝓝 y := hFY.preimage_mem_nhds (isOpen_Iio.mem_nhds hFneg)
  have hcompl : (D.carrier : Set (Space (m + 1)))ᶜ ∈ 𝓝 y := by
    apply mem_of_superset (inter_mem (hU.mem_nhds hy.2) hneg)
    intro z hz hzΩ
    have hs := (hUsub hz.1).mp hzΩ
    have hn := hz.2
    change (e z).2 - g (e z).1 < 0 at hn
    linarith
  refine ⟨y,hy.1,?_⟩
  have hInt : y ∈ interior (D.carrier : Set (Space (m + 1)))ᶜ :=
    mem_interior_iff_mem_nhds.mpr hcompl
  simpa only [interior_compl, mem_compl_iff] using hInt

 theorem boundary_mem_exteriorAccessible
    (D : SmoothBoundedDomain (m + 1)) (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (x : Space (m + 1)) (hx : x ∈ frontier (D.carrier : Set (Space (m + 1))))
    (hne : a x ≠ 0) : x ∈ exteriorAccessible D.carrier a := by
  have hxR := mem_regularNeighborhood_of_continuous_closure D a ha
    (frontier_subset_closure hx) hne
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_regularNeighborhood D.carrier a).mem_nhds hxR)
  obtain ⟨y,hy,hyout⟩ := exists_exterior_in_open_of_boundary D x hx
    (ball x r) isOpen_ball (mem_ball_self hr)
  refine ⟨y,hyout,?_⟩
  exact (isPreconnected_ball.subset_connectedComponentIn hy hball) (mem_ball_self hr)

 theorem regular_component_joined_boundary_accessible
    (D : SmoothBoundedDomain (m + 1)) (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (C : Set (Space (m + 1))) (hC : IsPreconnected C)
    (hCR : C ⊆ (D.carrier : Set (Space (m + 1))) ∩ {x | a x ≠ 0})
    (y : Space (m + 1)) (hy : y ∈ frontier (D.carrier : Set (Space (m + 1))))
    (hyC : y ∈ closure C) (hne : a y ≠ 0) : C ⊆ exteriorAccessible D.carrier a := by
  obtain ⟨x₀,hx₀,hyU⟩ := boundary_mem_exteriorAccessible D a ha y hy hne
  have hyR : y ∈ regularNeighborhood D.carrier a := accessibleFrom_subset D.carrier a x₀ hyU
  have hsub : C ⊆ regularNeighborhood D.carrier a := by
    intro x hx
    exact mem_regularNeighborhood_of_continuous_closure D a ha
      (subset_closure (hCR hx).1) (hCR hx).2
  have hconn : IsPreconnected (insert y C) :=
    hC.subset_closure (subset_insert y C) (insert_subset hyC subset_closure)
  have hconnsub : insert y C ⊆ regularNeighborhood D.carrier a := insert_subset hyR hsub
  have hcomp := hconn.subset_connectedComponentIn (mem_insert y C) hconnsub
  intro x hx
  refine ⟨x₀,hx₀,?_⟩
  change x ∈ connectedComponentIn (regularNeighborhood D.carrier a) x₀
  rw [connectedComponentIn_eq hyU]
  exact hcomp (mem_insert_of_mem y hx)

end WeightedCalderon.Accessibility

end
