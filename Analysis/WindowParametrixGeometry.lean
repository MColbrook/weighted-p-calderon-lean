module

public import EuclideanPoleCutoffs

/-! Genuine plateau/annulus geometry inside one prescribed open window,
without replacing that window by a smaller inverse domain. This supports
the universal prescribed-ball formulation of Green comparison. The cutoff
and separated inner/transition windows are constructed from openness.
New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open Filter Set
open WeightedCalderon.WeakProblem
open scoped Topology

 theorem exists_parametrix_geometry_in_window {n : ℕ}
    (W : TopologicalSpace.Opens (Space n)) (q : Space n) (hq : q ∈ W) :
    ∃ (χ : SmoothTest W) (B U Q : Set (Space n)),
      IsOpen B ∧ IsOpen U ∧ IsOpen Q ∧ q ∈ Q ∧
      (∀ x ∈ B, χ x = 1) ∧ Q ⊆ B ∧ Q ⊆ (W : Set (Space n)) ∧ U ⊆ (W : Set (Space n)) ∧
      Disjoint U Q ∧ tsupport (χ : Space n → ℝ) \ B ⊆ U ∧
      IsCompact (closure Q) ∧ closure Q ⊆ B ∩ (W : Set (Space n)) := by
  obtain ⟨β,hβ,hβc,hβW,hβrange,hβone,hβsmall,hβzero⟩ :=
    exists_euclidean_pole_cutoffs (W : Set (Space n)) W.isOpen q hq
  let χ : SmoothTest W := ⟨β 0,hβ 0,hβc 0,hβW 0⟩
  let B := interior {x : Space n | χ x = 1}
  have hB : IsOpen B := isOpen_interior
  have hqB : q ∈ B := mem_interior_iff_mem_nhds.mpr (hβone 0)
  have hχone : ∀ x ∈ B, χ x = 1 := by
    intro x hx
    have he : x ∈ {z : Space n | χ z = 1} :=
      interior_subset (show x ∈ interior {z : Space n | χ z = 1} from hx)
    exact he
  obtain ⟨Q,hQ,hqQ,hQBW,hQc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (hB.inter W.isOpen) (singleton_subset_iff.mpr ⟨hqB,hq⟩)
  let U := (W : Set (Space n)) \ closure Q
  have hU : IsOpen U := W.isOpen.sdiff isClosed_closure
  have hQB : Q ⊆ B := fun x hx => (hQBW (subset_closure hx)).1
  have hQW : Q ⊆ (W : Set (Space n)) := fun x hx => (hQBW (subset_closure hx)).2
  have hUQ : Disjoint U Q := disjoint_left.mpr fun x hx hq => hx.2 (subset_closure hq)
  have htrans : tsupport (χ : Space n → ℝ) \ B ⊆ U := by
    intro x hx
    exact ⟨χ.tsupport_subset hx.1,fun h => hx.2 (hQBW h).1⟩
  exact ⟨χ,B,U,Q,hB,hU,hQ,hqQ (mem_singleton q),hχone,hQB,hQW,sdiff_subset,hUQ,htrans,hQc,hQBW⟩

end WeightedCalderon.GreenSource
end
