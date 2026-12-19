module
public import FiniteBoxObservationWindow
/-! Stronger companion retaining compactly interior added boxes. The actual
finite-radius proof is reused verbatim with one previously internal field
exposed; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

theorem exists_finite_box_window_with_anchor_and_interior_added_boxes
    {n : ℕ} (U L : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hL : IsCompact L) (hLc : IsConnected L) (hLU : L ⊆ U)
    (q a0 b0 : Fin n → ℝ) (hqL : q ∈ L)
    (hq0 : q ∈ openCoordinateBox a0 b0) :
    ∃ (s : Finset L) (r : ℝ), 0 < r ∧ s.Nonempty ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ k, i.val k + r ≠ j.val k - r) ∧
      (∀ i ∈ s, ∀ k, i.val k + r ≠ a0 k ∧ b0 k ≠ i.val k - r) ∧
      L ⊆ ⋃ i ∈ s, ball i.val r ∧
      closure (⋃ i ∈ s, ball i.val r) ⊆ U ∧
      let V := openCoordinateBox a0 b0 ∪ ⋃ i ∈ s, ball i.val r
      IsOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧
        closure V ⊆ closure (openCoordinateBox a0 b0) ∪ U := by
  classical
  obtain ⟨delta, hdelta, hdeltaU⟩ := hL.exists_thickening_subset_open hU hLU
  have hcover : L ⊆ ⋃ i : L, ball i.val (delta / 4) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s0, hs0⟩ := hL.elim_finite_subcover
    (fun i : L => ball i.val (delta / 4)) (fun _ => isOpen_ball) hcover
  let s := insert (⟨q, hqL⟩ : L) s0
  have hsn : s.Nonempty := ⟨⟨q, hqL⟩, Finset.mem_insert_self _ _⟩
  let I := {i : L // i ∈ s}
  let bad1 : Finset ℝ := Finset.univ.image
    (fun t : I × I × Fin n => (t.2.1.val.val t.2.2 - t.1.val.val t.2.2) / 2)
  let bad2 : Finset ℝ := Finset.univ.image
    (fun t : I × Fin n => a0 t.2 - t.1.val.val t.2)
  let bad3 : Finset ℝ := Finset.univ.image
    (fun t : I × Fin n => t.1.val.val t.2 - b0 t.2)
  let bad := bad1 ∪ bad2 ∪ bad3
  have hInf : (Ioo (delta / 4) (delta / 2)).Infinite :=
    Set.Ioo_infinite (by linarith)
  have hnot : ¬ Ioo (delta / 4) (delta / 2) ⊆ (bad : Set ℝ) :=
    fun h => hInf (bad.finite_toSet.subset h)
  obtain ⟨r, hrange, hrbad⟩ := Set.not_subset.mp hnot
  have hr : 0 < r := lt_trans (by positivity) hrange.1
  have hsep : ∀ i ∈ s, ∀ j ∈ s, ∀ k, i.val k + r ≠ j.val k - r := by
    intro i hi j hj k heq
    apply hrbad
    have hmem : r ∈ bad1 := by
      apply Finset.mem_image.mpr
      refine ⟨(⟨i, hi⟩, ⟨j, hj⟩, k), Finset.mem_univ _, ?_⟩
      dsimp
      linarith
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
  have hsep0 : ∀ i ∈ s, ∀ k, i.val k + r ≠ a0 k ∧ b0 k ≠ i.val k - r := by
    intro i hi k
    constructor
    · intro heq
      apply hrbad
      have hmem : r ∈ bad2 := by
        apply Finset.mem_image.mpr
        refine ⟨(⟨i, hi⟩, k), Finset.mem_univ _, ?_⟩
        dsimp
        linarith
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · intro heq
      apply hrbad
      have hmem : r ∈ bad3 := by
        apply Finset.mem_image.mpr
        refine ⟨(⟨i, hi⟩, k), Finset.mem_univ _, ?_⟩
        dsimp
        linarith
      exact Finset.mem_union_right _ hmem
  let E := ⋃ i ∈ s, ball i.val r
  let F := ⋃ i ∈ s, closedBall i.val r
  have hLE : L ⊆ E := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs0 hx)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi,
      (ball_subset_ball hrange.1.le) hxi⟩
  have hFU : F ⊆ U := by
    rintro x hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
    apply hdeltaU
    exact (ball_subset_thickening i.property delta)
      ((closedBall_subset_ball (by linarith [hrange.2] : r < delta)) hxi)
  have hFc : IsCompact F :=
    s.finite_toSet.isCompact_biUnion (fun i _ => isCompact_closedBall i.val r)
  have hEc : IsConnected E := by
    let T (i : {i : L // i ∈ s}) := L ∪ ball i.val.val r
    have hT (i : {i : L // i ∈ s}) : IsConnected (T i) :=
      hLc.union ⟨i.val.val, i.val.property, mem_ball_self hr⟩
        ((convex_ball i.val.val r).isConnected ⟨i.val.val, mem_ball_self hr⟩)
    have hpre : IsPreconnected (⋃ i, T i) :=
      isPreconnected_iUnion ⟨q, mem_iInter.mpr (fun _ => Or.inl hqL)⟩
        (fun i => (hT i).isPreconnected)
    have hEq : (⋃ i, T i) = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        rcases hxi with hx | hx
        · exact hLE hx
        · exact mem_iUnion₂.mpr ⟨i.val, i.property, hx⟩
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion.mpr ⟨⟨i, hi⟩, Or.inr hxi⟩
    exact ⟨⟨q, hLE hqL⟩, hEq ▸ hpre⟩
  have hEcloseU : closure E ⊆ U := by
    apply (closure_minimal ?_ hFc.isClosed).trans hFU
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi, ball_subset_closedBall hxi⟩
  have hB0c : IsCompact (closure (openCoordinateBox a0 b0)) := by
    apply (isCompact_closedCoordinateBox a0 b0).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isCompact_closedCoordinateBox a0 b0).isClosed
    intro x hx j
    exact ⟨(hx j).1.le, (hx j).2.le⟩
  let V := openCoordinateBox a0 b0 ∪ E
  have hlarge : closure V ⊆ closure (openCoordinateBox a0 b0) ∪ F := by
    apply closure_minimal _ (hB0c.union hFc).isClosed
    rintro x (hx | hx)
    · exact Or.inl (subset_closure hx)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, ball_subset_closedBall hxi⟩)
  refine ⟨s, r, hr, hsn, hsep, hsep0, hLE, hEcloseU, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_openCoordinateBox a0 b0).union
      (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball)))
  · have hB0conv : Convex ℝ (openCoordinateBox a0 b0) := by
      have heq : openCoordinateBox a0 b0 = ⋂ j, (fun x : Fin n → ℝ => x j) ⁻¹' Ioo (a0 j) (b0 j) := by
        ext x; simp [openCoordinateBox]
      rw [heq]
      exact convex_iInter (fun j => (convex_Ioo (a0 j) (b0 j)).linear_preimage
        ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).toLinearMap))
    exact (hB0conv.isConnected ⟨q, hq0⟩).union ⟨q, hq0, hLE hqL⟩ hEc
  · exact (hB0c.union hFc).of_isClosed_subset isClosed_closure hlarge
  · exact hlarge.trans (union_subset_union_right _ hFU)

end WeightedCalderon.ObservationGeometry
