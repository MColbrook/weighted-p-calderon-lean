module
public import FiniteBoxLipschitzBoundary
public import FiniteBoxObservationWindowInterior
public import CompactConnectedPiObservationCore
/-! A connected bounded Lipschitz observation window containing an arbitrary
compact subset of a connected regular room and a prescribed boundary-anchor
box. Added rectangular tubes have closure inside the SAME regular room.
The anchor box itself is retained exactly; no zero-extended room is substituted.
Codex AI; constructive finite geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem exists_connected_lipschitz_box_observation
    {n : ℕ} (U K : Set (Fin (n+1) → ℝ)) (hU : IsOpen U)
    (hConn : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (a0 b0 : Fin (n+1) → ℝ)
    (hB0U : openCoordinateBox a0 b0 ⊆ U)
    (hB0ne : (openCoordinateBox a0 b0).Nonempty) :
    ∃ V : Set (Fin (n+1) → ℝ), IsOpen V ∧ IsConnected V ∧
      Bornology.IsBounded V ∧ IsCompact (closure V) ∧
      HasLipschitzGraphBoundary V ∧ K ⊆ V ∧
      openCoordinateBox a0 b0 ⊆ V ∧ V ⊆ U ∧
      closure V ⊆ closure (openCoordinateBox a0 b0) ∪ U ∧
      ∃ (I : Type) (s : Finset I) (a b : I → Fin (n+1) → ℝ),
        (∀ i ∈ s, ∀ j, a i j < b i j) ∧
        (∀ i ∈ s, ∀ k ∈ s, ∀ j, b i j ≠ a k j) ∧
        V = ⋃ i ∈ s, openCoordinateBox (a i) (b i) := by
  classical
  obtain ⟨q, hq0⟩ := hB0ne
  obtain ⟨L, hLc, hLconn, hKL, hqL, hLU⟩ :=
    exists_compact_connected_pi_core U K hU hConn hK hKU q (hB0U hq0)
  obtain ⟨s, r, hr, hsn, hsep, hsep0, hLE, hEclose,
      hVopen, hVconn, hVcompact, hVclose⟩ :=
    exists_finite_box_window_with_anchor_and_interior_added_boxes
      U L hU hLc hLconn hLU q a0 b0 hqL hq0
  let E := ⋃ i ∈ s, ball i.val r
  let V := openCoordinateBox a0 b0 ∪ E
  let v : Finset (Option L) := insert none (s.image some)
  let aa : Option L → Fin (n+1) → ℝ := fun i =>
    match i with
    | none => a0
    | some j => fun k => j.val k - r
  let bb : Option L → Fin (n+1) → ℝ := fun i =>
    match i with
    | none => b0
    | some j => fun k => j.val k + r
  have hsome (i : L) : some i ∈ v ↔ i ∈ s := by
    simp [v]
  have hwidth : ∀ i ∈ v, ∀ k, aa i k < bb i k := by
    intro i hi k
    cases i with
    | none => exact lt_trans (hq0 k).1 (hq0 k).2
    | some i => dsimp [aa, bb]; linarith
  have hdisjoint : ∀ i ∈ v, ∀ j ∈ v, ∀ k, bb i k ≠ aa j k := by
    intro i hi j hj k
    cases i with
    | none =>
      cases j with
      | none =>
        have hh := lt_trans (hq0 k).1 (hq0 k).2
        simpa [aa, bb] using hh.ne'
      | some j =>
        simpa [aa, bb] using (hsep0 j ((hsome j).mp hj) k).2
    | some i =>
      cases j with
      | none => simpa [aa, bb] using (hsep0 i ((hsome i).mp hi) k).1
      | some j => simpa [aa, bb] using hsep i ((hsome i).mp hi) j ((hsome j).mp hj) k
  have hEq : V = ⋃ i ∈ v, openCoordinateBox (aa i) (bb i) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _, hx⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        rw [ball_eq_openCoordinateBox i.val hr] at hxi
        exact mem_iUnion₂.mpr ⟨some i, (hsome i).mpr hi, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      cases i with
      | none => exact Or.inl hxi
      | some i =>
        apply Or.inr
        apply mem_iUnion₂.mpr
        refine ⟨i, (hsome i).mp hi, ?_⟩
        rw [ball_eq_openCoordinateBox i.val hr]
        exact hxi
  have hLip : HasLipschitzGraphBoundary V := by
    rw [hEq]
    exact finite_boxes_have_lipschitz_boundary v aa bb hwidth hdisjoint
  refine ⟨V, hVopen, hVconn, hVcompact.isBounded.subset subset_closure,
    hVcompact, hLip, ?_, subset_union_left, ?_, hVclose, ?_⟩
  · exact hKL.trans (fun _ hx => Or.inr (hLE hx))
  · rintro x (hx | hx)
    · exact hB0U hx
    · exact hEclose (subset_closure hx)

  · exact ⟨Option L, v, aa, bb, hwidth, hdisjoint, hEq⟩

end WeightedCalderon.ObservationGeometry
