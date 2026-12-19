module
public import FiniteBoxObservationWindow
public import SignedOrthantLipschitzChart

/-! Finite rectangular unions with no opposite-face coincidence have genuine
local Lipschitz graph boundary. At every frontier point the active faces have
consistent coordinate signs. Their signed diagonal is transverse to every
active face; finite min/max gives the actual graph height. This covers arbitrary
finite unions, including corners and nonconvex connected windows.
Codex AI; Mathlib topology and attributed finite
Lipschitz envelope calculus reused. No regular-value assertion is postulated. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/-- Standard local strict-epigraph definition of Lipschitz boundary in actual
continuous linear coordinates. The height is genuinely globally Lipschitz;
the side identity is required on a neighborhood of each frontier point. -/
def HasLipschitzGraphBoundary {n : ℕ} (V : Set (Fin (n+1) → ℝ)) : Prop :=
  ∀ x ∈ frontier V,
    ∃ (e : (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ))
      (K : NNReal) (g : (Fin n → ℝ) → ℝ),
      LipschitzWith K g ∧ (e x).2 = g (e x).1 ∧
        ∀ᶠ y in 𝓝 x, y ∈ V ↔ g (e y).1 < (e y).2

theorem finite_boxes_have_lipschitz_boundary
    {n : ℕ} {I : Type*} (s : Finset I)
    (a b : I → Fin (n+1) → ℝ)
    (hwidth : ∀ i ∈ s, ∀ j, a i j < b i j)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, ∀ j, b i j ≠ a k j) :
    HasLipschitzGraphBoundary (⋃ i ∈ s, openCoordinateBox (a i) (b i)) := by
  classical
  let V := ⋃ i ∈ s, openCoordinateBox (a i) (b i)
  let C := ⋃ i ∈ s, closedCoordinateBox (a i) (b i)
  have hVopen : IsOpen V := isOpen_iUnion (fun i =>
    isOpen_iUnion (fun _ => isOpen_openCoordinateBox (a i) (b i)))
  have hCc : IsCompact C :=
    s.finite_toSet.isCompact_biUnion (fun i _ => isCompact_closedCoordinateBox (a i) (b i))
  have hVC : V ⊆ C := by
    rintro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨i, hi, fun j => ⟨(hiy j).1.le, (hiy j).2.le⟩⟩
  intro x hx
  have hxnot : x ∉ V := by
    have hn : x ∉ interior V := hx.2
    simpa only [hVopen.interior_eq] using hn
  have hxC : x ∈ C := (closure_minimal hVC hCc.isClosed) hx.1
  let u := s.filter (fun i => x ∈ closedCoordinateBox (a i) (b i))
  let t (i : I) := Finset.univ.filter (fun j => a i j = x j ∨ b i j = x j)
  have hun : u.Nonempty := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxC
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  have ht (i : I) (hi : i ∈ u) : (t i).Nonempty := by
    obtain ⟨his, hix⟩ := Finset.mem_filter.mp hi
    by_contra hnone
    have hemp : t i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have hno (j : Fin (n+1)) : ¬ (a i j = x j ∨ b i j = x j) := by
      have hj : j ∉ t i := by rw [hemp]; simp
      simpa only [t, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    apply hxnot
    apply mem_iUnion₂.mpr
    refine ⟨i, his, ?_⟩
    intro j
    exact ⟨lt_of_le_of_ne (hix j).1 (not_or.mp (hno j)).1,
      lt_of_le_of_ne (hix j).2 (Ne.symm (not_or.mp (hno j)).2)⟩
  let sig (j : Fin (n+1)) : ℝ := if ∃ i ∈ s, a i j = x j then 1 else -1
  have hsig (j : Fin (n+1)) : (sig j)^2 = 1 := by
    dsimp [sig]
    split_ifs <;> norm_num
  have hsiglo (i : I) (hi : i ∈ s) (j : Fin (n+1)) (h : a i j = x j) :
      sig j = 1 := by
    have hh : ∃ k ∈ s, a k j = x j := ⟨i, hi, h⟩
    simp only [sig, if_pos hh]
  have hsighi (i : I) (hi : i ∈ s) (j : Fin (n+1)) (h : b i j = x j) :
      sig j = -1 := by
    have hn : ¬ ∃ k ∈ s, a k j = x j := by
      rintro ⟨k, hk, hka⟩
      exact hsep i hi k hk j (h.trans hka.symm)
    simp only [sig, if_neg hn]
  have hlocal (i : I) (hi : i ∈ s) :
      ∀ᶠ y in 𝓝 x, y ∈ openCoordinateBox (a i) (b i) ↔
        i ∈ u ∧ ∀ j ∈ t i, 0 < sig j * (y j - x j) := by
    by_cases hiu : i ∈ u
    · have hix := (Finset.mem_filter.mp hiu).2
      have hnear (j : Fin (n+1)) :
          ∀ᶠ y in 𝓝 x, (a i j < x j → a i j < y j) ∧
            (x j < b i j → y j < b i j) := by
        have hlo : ∀ᶠ y in 𝓝 x, a i j < x j → a i j < y j := by
          by_cases hh : a i j < x j
          · filter_upwards [(continuous_apply j).continuousAt.eventually
              (Ioi_mem_nhds hh)] with y hy
            exact fun _ => hy
          · exact Filter.Eventually.of_forall (fun _ h => (hh h).elim)
        have hhi : ∀ᶠ y in 𝓝 x, x j < b i j → y j < b i j := by
          by_cases hh : x j < b i j
          · filter_upwards [(continuous_apply j).continuousAt.eventually
              (Iio_mem_nhds hh)] with y hy
            exact fun _ => hy
          · exact Filter.Eventually.of_forall (fun _ h => (hh h).elim)
        exact hlo.and hhi
      filter_upwards [Filter.eventually_all.mpr hnear] with y hy
      constructor
      · intro hiy
        refine ⟨hiu, ?_⟩
        intro j hj
        obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
        rcases hj with hlo | hhi
        · rw [hsiglo i hi j hlo]
          have := (hiy j).1
          linarith
        · rw [hsighi i hi j hhi]
          have := (hiy j).2
          linarith
      · rintro ⟨_, hfaces⟩
        intro j
        by_cases hlo : a i j = x j
        · have hf := hfaces j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlo⟩)
          rw [hsiglo i hi j hlo] at hf
          exact ⟨by linarith, (hy j).2 (by rw [← hlo]; exact hwidth i hi j)⟩
        · by_cases hhi : b i j = x j
          · have hf := hfaces j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hhi⟩)
            rw [hsighi i hi j hhi] at hf
            exact ⟨(hy j).1 (by rw [← hhi]; exact hwidth i hi j), by linarith⟩
          · exact ⟨(hy j).1 (lt_of_le_of_ne (hix j).1 hlo),
              (hy j).2 (lt_of_le_of_ne (hix j).2 (Ne.symm hhi))⟩
    · have hxout : x ∉ closedCoordinateBox (a i) (b i) := by
        intro h
        exact hiu (Finset.mem_filter.mpr ⟨hi, h⟩)
      have hnb := (isCompact_closedCoordinateBox (a i) (b i)).isClosed.isOpen_compl.mem_nhds hxout
      filter_upwards [hnb] with y hy
      constructor
      · intro hiy
        exact (hy (fun j => ⟨(hiy j).1.le, (hiy j).2.le⟩)).elim
      · rintro ⟨h, _⟩
        exact (hiu h).elim
  obtain ⟨K, g, hg, hxg, hgraph⟩ :=
    exists_signed_orthant_lipschitz_graph u hun t ht sig hsig x
  refine ⟨signedNormalShear sig hsig, K, g, hg, hxg, ?_⟩
  filter_upwards [(Filter.eventually_all_finset s).mpr hlocal] with y hy
  constructor
  · intro hiy
    obtain ⟨i, hi, hbox⟩ := mem_iUnion₂.mp hiy
    obtain ⟨hiu, hfaces⟩ := (hy i hi).mp hbox
    exact (hgraph y).mp ⟨i, hiu, hfaces⟩
  · intro hiy
    obtain ⟨i, hiu, hfaces⟩ := (hgraph y).mpr hiy
    have his := (Finset.mem_filter.mp hiu).1
    exact mem_iUnion₂.mpr ⟨i, his, (hy i his).mpr ⟨hiu, hfaces⟩⟩

end WeightedCalderon.ObservationGeometry
