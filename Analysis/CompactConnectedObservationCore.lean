module
public import WeakProblem
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! Compact connected cores inside actual open connected regular rooms.
This is a geometric construction, not a supplied observation-domain certificate.
Codex AI; reuses Mathlib paths, finite compact covers,
convex Euclidean balls and finite connected unions (Apache-2.0).
-/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric Topology
open WeightedCalderon.WeakProblem
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

private theorem connected_finite_anchored_union
    {X : Type*} [TopologicalSpace X] (q : X) {I : Type*}
    (s : Finset I) (C : I → Set X)
    (hC : ∀ i ∈ s, IsConnected (C i))
    (hq : ∀ i ∈ s, q ∈ C i) :
    IsConnected ({q} ∪ ⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConnected_singleton (x := q)
  | @insert i s hi ih =>
    have hsC : ∀ j ∈ s, IsConnected (C j) :=
      fun j hj => hC j (Finset.mem_insert_of_mem hj)
    have hsq : ∀ j ∈ s, q ∈ C j :=
      fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hleft := ih hsC hsq
    have hright := hC i (Finset.mem_insert_self _ _)
    have hmeet : (({q} ∪ ⋃ j ∈ s, C j) ∩ C i).Nonempty :=
      ⟨q, Or.inl (mem_singleton q), hq i (Finset.mem_insert_self _ _)⟩
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left,
      union_assoc, union_left_comm, union_comm] using hleft.union hmeet hright

/-- Every compact subset of an open connected Euclidean room lies in one
compact connected core of that SAME room, containing any prescribed anchor.
The compact subset may be empty or disconnected. -/
theorem exists_compact_connected_core
    {n : ℕ} (U K : Set (Space n)) (hU : IsOpen U)
    (hConn : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (q : Space n) (hq : q ∈ U) :
    ∃ L : Set (Space n), IsCompact L ∧ IsConnected L ∧
      K ⊆ L ∧ q ∈ L ∧ L ⊆ U := by
  classical
  have hPath := hU.isConnected_iff_isPathConnected.mp hConn
  have hb (x : K) : ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ U := by
    obtain ⟨r, hr, hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU x.property))
    refine ⟨r / 2, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith : r / 2 < r)).trans hBU
  choose r hr hBU using hb
  have hp (x : K) : ∃ p : Path q x.val, ∀ t, p t ∈ U :=
    hPath.joinedIn q hq x.val (hKU x.property)
  choose p hpU using hp
  let C (x : K) : Set (Space n) := Set.range (p x) ∪ closedBall x.val (r x)
  have hCc (x : K) : IsCompact (C x) :=
    (isCompact_range (p x).continuous).union (isCompact_closedBall _ _)
  have hCconn (x : K) : IsConnected (C x) := by
    have hB := (convex_closedBall x.val (r x)).isConnected
      ⟨x.val, mem_closedBall_self (hr x).le⟩
    apply (isConnected_range (p x).continuous).union _ hB
    exact ⟨x.val, ⟨1, (p x).target⟩, mem_closedBall_self (hr x).le⟩
  have hqC (x : K) : q ∈ C x := Or.inl ⟨0, (p x).source⟩
  have hCU (x : K) : C x ⊆ U := by
    rintro z (⟨t, rfl⟩ | hz)
    · exact hpU x t
    · exact hBU x hz
  have hcover : K ⊆ ⋃ x : K, ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball) hcover
  let L := {q} ∪ ⋃ x ∈ s, C x
  have hLc : IsCompact L := by
    apply isCompact_singleton.union
    exact s.finite_toSet.isCompact_biUnion (fun x _ => hCc x)
  have hLconn : IsConnected L :=
    connected_finite_anchored_union q s C (fun x _ => hCconn x) (fun x _ => hqC x)
  refine ⟨L, hLc, hLconn, ?_, Or.inl (mem_singleton q), ?_⟩
  · intro x hx
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact Or.inr (mem_iUnion₂.mpr ⟨y, hys,
      Or.inr (ball_subset_closedBall hxy)⟩)
  · rintro x (hx | hx)
    · simpa only [mem_singleton_iff] using hx ▸ hq
    · obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
      exact hCU y hxy

end WeightedCalderon.ObservationGeometry
