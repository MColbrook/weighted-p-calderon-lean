module
public import WeakProblem
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Thickening
/-! Literal finite Euclidean balls and genuine positive-radius path tubes in
the SAME open connected observation domain. Both radii are chosen before the
finite family; closed balls and ENTIRE tube closures remain in that domain.
Codex AI; Mathlib path connectivity, compact covers,
actual metric thickening and compact uniform neighborhoods reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def HasFiniteBallTubeCover {n : ℕ} (V K : Set (Space n)) : Prop :=
  ∀ q ∈ V, ∃ (s : Finset K) (r delta : ℝ)
    (paths : (i : {x : K // x ∈ s}) → Path q i.val.val),
    0 < r ∧ 0 < delta ∧ K ⊆ ⋃ i ∈ s, ball i.val r ∧
    ∀ i : {x : K // x ∈ s},
      closedBall i.val.val r ⊆ V ∧
      (∀ t, paths i t ∈ V) ∧
      closure (thickening delta (Set.range (paths i))) ⊆ V

theorem actual_finite_ball_tube_cover
    {n : ℕ} (V K : Set (Space n)) (hV : IsOpen V) (hConn : IsConnected V)
    (hK : IsCompact K) (hKV : K ⊆ V) : HasFiniteBallTubeCover V K := by
  classical
  intro q hq
  obtain ⟨eps, heps, hepsV⟩ := hK.exists_thickening_subset_open hV hKV
  let r := eps / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hcover : K ⊆ ⋃ i : K, ball i.val r := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun i : K => ball i.val r) (fun _ => isOpen_ball) hcover
  have hPath := hV.isConnected_iff_isPathConnected.mp hConn
  have hp (i : K) : ∃ p : Path q i.val, ∀ t, p t ∈ V :=
    hPath.joinedIn q hq i.val (hKV i.property)
  choose path hpV using hp
  let M := {q} ∪ ⋃ i ∈ s, Set.range (path i)
  have hMc : IsCompact M :=
    isCompact_singleton.union
      (s.finite_toSet.isCompact_biUnion (fun i _ => isCompact_range (path i).continuous))
  have hMV : M ⊆ V := by
    rintro x (hx | hx)
    · simpa only [mem_singleton_iff] using hx ▸ hq
    · obtain ⟨i, _, t, rfl⟩ := mem_iUnion₂.mp hx
      exact hpV i t
  obtain ⟨delta, hdelta, hdeltaV⟩ := hMc.exists_cthickening_subset_open hV hMV
  refine ⟨s, r, delta, (fun i => path i.val), hr, hdelta, hs, ?_⟩
  intro i
  have hRange : Set.range (path i.val) ⊆ M :=
    fun x hx => Or.inr (mem_iUnion₂.mpr ⟨i.val, i.property, hx⟩)
  refine ⟨?_, hpV i.val, ?_⟩
  · exact ((closedBall_subset_ball (by dsimp [r]; linarith : r < eps)).trans
      (ball_subset_thickening i.val.property eps)).trans hepsV
  · exact (closure_thickening_subset_cthickening delta (Set.range (path i.val))).trans
      ((cthickening_subset_of_subset delta hRange).trans hdeltaV)

end WeightedCalderon.ObservationGeometry
