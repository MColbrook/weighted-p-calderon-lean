module

public import LocalBoundaryCutoff
public import CompactBackgroundBounds

/-! A genuine ambient regular collar follows from continuity of the
background gradient on the closed domain and nonvanishing on a compact
chosen boundary set. Only points inside the domain are constrained. No
behavior of the arbitrary gradient representative outside the closed
domain is required, and no collar estimate is assumed as a field.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter

variable {n : ℕ}

theorem exists_regular_collar_of_continuousOn_closure
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    (K : Set (Space n)) (hK : IsCompact K)
    (hKΩ : K ⊆ closure (D.carrier : Set (Space n)))
    (hnz : ∀ x ∈ K, a x ≠ 0) :
    ∃ (δ : ℝ) (O : Set (Space n)), 0 < δ ∧ IsOpen O ∧ K ⊆ O ∧
      ∀ x ∈ (D.carrier : Set (Space n)) ∩ O, δ ≤ ‖a x‖ := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, ∅, zero_lt_one, isOpen_empty, ?_, ?_⟩
    · simp [hKe]
    · simp
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hKne (ha.mono hKΩ).norm
  let δ : ℝ := ‖a z‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (hnz z hz))
  let S := closure (D.carrier : Set (Space n))
  letI : CompactSpace S := isCompact_iff_compactSpace.mp D.bounded.isCompact_closure
  let A : Set S := {x | ‖a x.val‖ ≤ δ}
  have hf : Continuous (fun x : S => ‖a x.val‖) := continuousOn_iff_continuous_restrict.mp ha.norm
  have hAc : IsClosed A := isClosed_le hf continuous_const
  let B : Set (Space n) := Subtype.val '' A
  have hBc : IsClosed B := (hAc.isCompact.image continuous_subtype_val).isClosed
  refine ⟨δ, Bᶜ, hδ, hBc.isOpen_compl, ?_, ?_⟩
  · intro x hx
    intro hxb
    obtain ⟨y, hy, hyx⟩ := hxb
    have hb : ‖a x‖ ≤ δ := by
      change ‖a y.val‖ ≤ δ at hy
      rwa [hyx] at hy
    have hm : ‖a z‖ ≤ ‖a x‖ := hmin hx
    dsimp [δ] at hb
    linarith [norm_pos_iff.mpr (hnz z hz)]
  · intro x hx
    by_contra hb
    have hxS : x ∈ S := subset_closure hx.1
    have hxa : (⟨x, hxS⟩ : S) ∈ A := (not_le.mp hb).le
    exact hx.2 ⟨⟨x, hxS⟩, hxa, rfl⟩

end WeightedCalderon.WeakProblem

end
