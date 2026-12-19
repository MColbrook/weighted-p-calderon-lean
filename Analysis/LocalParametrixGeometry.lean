module

public import EuclideanPoleCutoffs
public import NoncriticalWindows

/-! Actual local cutoff geometry for the Green diagonal parametrix at
any regular point. A small noncritical window and positive gradient band,
a genuine compact smooth cutoff with an open plateau, a smaller inner
window and a disjoint transition window are constructed from openness and
continuity. No cutoff, local band or separated-window witness is an
extra input to the eventual local existence theorem.
New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WeightedCalderon.GreenSource
open Filter Set Metric
open WeightedCalderon.WeakProblem
open scoped Topology

variable {n : ℕ}

 theorem exists_local_parametrix_geometry
    (R : Set (Space n)) (hR : IsOpen R) (a : Space n → Space n)
    (ha : ContinuousOn a R) (hne : ∀ x ∈ R, a x ≠ 0) (q : Space n) (hq : q ∈ R) :
    ∃ (δ : ℝ) (W : TopologicalSpace.Opens (Space n)) (χ : SmoothTest W)
        (B U Q : Set (Space n)),
      0 < δ ∧ Bornology.IsBounded (W : Set (Space n)) ∧ IsCompact (closure (W : Set (Space n))) ∧
      closure (W : Set (Space n)) ⊆ R ∧ (∀ x ∈ W, δ ≤ ‖a x‖) ∧
      IsOpen B ∧ IsOpen U ∧ IsOpen Q ∧ q ∈ Q ∧
      (∀ x ∈ B, χ x = 1) ∧ Q ⊆ B ∧ Q ⊆ (W : Set (Space n)) ∧ U ⊆ (W : Set (Space n)) ∧
      Disjoint U Q ∧ tsupport (χ : Space n → ℝ) \ B ⊆ U ∧
      IsCompact (closure Q) ∧ closure Q ⊆ B ∩ (W : Set (Space n)) ∧
      ∃ r : ℝ, 0 < r ∧ (W : Set (Space n)) = Metric.ball q r := by
  obtain ⟨δ,O,hO,hδ,hqO,hOc,hOR,hbandO⟩ :=
    exists_noncritical_window_in R hR a ha hne R hR q hq hq
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO q hqO
  let s := r/2
  have hs : 0 < s := by dsimp [s];positivity
  let W0 := Metric.ball q s
  have hW : IsOpen W0 := Metric.isOpen_ball
  have hqW : q ∈ W0 := Metric.mem_ball_self hs
  have hWc : IsCompact (closure W0) := isBounded_ball.isCompact_closure
  have hWO : closure W0 ⊆ O := by
    intro x hx
    apply hball
    have hc : x ∈ Metric.closedBall q s :=
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hx
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hc) (by dsimp [s];linarith)
  have hWR : closure W0 ⊆ R ∩ R := fun x hx => hOR (subset_closure (hWO hx))
  have hband : ∀ x ∈ W0, δ ≤ ‖a x‖ := fun x hx => hbandO x (hWO (subset_closure hx))
  let W : TopologicalSpace.Opens (Space n) := ⟨W0,hW⟩
  obtain ⟨β,hβ,hβc,hβW,hβrange,hβone,hβsmall,hβzero⟩ := exists_euclidean_pole_cutoffs W0 hW q hqW
  let χ : SmoothTest W := ⟨β 0,hβ 0,hβc 0,hβW 0⟩
  let B := interior {x : Space n | χ x = 1}
  have hB : IsOpen B := isOpen_interior
  have hqB : q ∈ B := mem_interior_iff_mem_nhds.mpr (hβone 0)
  have hχone : ∀ x ∈ B, χ x = 1 := by
    intro x hx
    have he : x ∈ {z : Space n | χ z = 1} := interior_subset (show x ∈ interior {z : Space n | χ z = 1} from hx)
    exact he
  obtain ⟨Q,hQ,hqQ,hQBW,hQc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (hB.inter W.isOpen) (singleton_subset_iff.mpr ⟨hqB,hqW⟩)
  let U := (W : Set (Space n)) \ closure Q
  have hU : IsOpen U := W.isOpen.sdiff isClosed_closure
  have hQB : Q ⊆ B := fun x hx => (hQBW (subset_closure hx)).1
  have hQW : Q ⊆ (W : Set (Space n)) := fun x hx => (hQBW (subset_closure hx)).2
  have hUQ : Disjoint U Q := disjoint_left.mpr fun x hx hq => hx.2 (subset_closure hq)
  have htrans : tsupport (χ : Space n → ℝ) \ B ⊆ U := by
    intro x hx
    exact ⟨χ.tsupport_subset hx.1,fun h => hx.2 (hQBW h).1⟩
  refine ⟨δ,W,χ,B,U,Q,hδ,hWc.isBounded.subset subset_closure,hWc,?_,hband,hB,hU,hQ,?_,hχone,hQB,hQW,
    sdiff_subset,hUQ,htrans,hQc,hQBW,s,hs,rfl⟩
  · exact fun x hx => (hWR hx).1
  · exact hqQ (mem_singleton q)

end WeightedCalderon.GreenSource
end
