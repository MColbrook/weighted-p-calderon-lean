module

public import RegularCollarFromContinuity
public import Mathlib.Topology.Connected.LocallyConnected

/-! The actual open region in which the background has a local positive
lower bound inside Omega. Exterior values of its arbitrary representative
are unconstrained. Its intersection with Omega is exactly the regular set
for a continuous background. Each component anchored at an exterior point
is genuinely open and preconnected and contains a genuine exterior ball.
No weighted estimate, source solver or accessibility conclusion is a field.
New topology bridge: Codex AI; Mathlib connected components
and the project's actual continuity-to-regular-window proof are reused. -/

@[expose] public section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.Accessibility

open MeasureTheory Set Metric
open WeightedCalderon.WeakProblem

variable {n : ℕ}

 def regularNeighborhood (Ω : Set (Space n)) (a : Space n → Space n) : Set (Space n) :=
  {x | ∃ r : ℝ, 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ y ∈ Ω ∩ ball x r, δ ≤ ‖a y‖}

 theorem isOpen_regularNeighborhood (Ω : Set (Space n)) (a : Space n → Space n) :
    IsOpen (regularNeighborhood Ω a) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r, hr, δ, hδ, hb⟩
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro z hz
  refine ⟨r / 2, half_pos hr, δ, hδ, ?_⟩
  intro y hy
  apply hb y
  refine ⟨hy.1, ?_⟩
  have hz' : dist z x < r / 2 := hz
  have hy' : dist y z < r / 2 := hy.2
  change dist y x < r
  exact (dist_triangle y z x).trans_lt (by linarith)

 theorem mem_regularNeighborhood_of_exterior
    (Ω : Set (Space n)) (a : Space n → Space n) {x : Space n}
    (hx : x ∉ closure Ω) : x ∈ regularNeighborhood Ω a := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
  refine ⟨r, hr, 1, zero_lt_one, ?_⟩
  intro y hy
  exact False.elim (hball hy.2 (subset_closure hy.1))

 theorem mem_regularNeighborhood_of_continuous_closure
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    {x : Space n} (hx : x ∈ closure (D.carrier : Set (Space n))) (hne : a x ≠ 0) :
    x ∈ regularNeighborhood (D.carrier : Set (Space n)) a := by
  obtain ⟨δ, O, hδ, hO, hKO, hb⟩ := exists_regular_collar_of_continuousOn_closure D a ha
    {x} isCompact_singleton (singleton_subset_iff.mpr hx) (by intro y hy; simpa only [mem_singleton_iff.mp hy] using hne)
  have hxO : x ∈ O := hKO (mem_singleton x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  exact ⟨r, hr, δ, hδ, fun y hy => hb y ⟨hy.1, hball hy.2⟩⟩

 theorem regularNeighborhood_nonzero_inside
    (Ω : Set (Space n)) (a : Space n → Space n) {x : Space n}
    (hx : x ∈ Ω) (hreg : x ∈ regularNeighborhood Ω a) : a x ≠ 0 := by
  obtain ⟨r, hr, δ, hδ, hb⟩ := hreg
  exact norm_pos_iff.mp (lt_of_lt_of_le hδ (hb x ⟨hx, mem_ball_self hr⟩))

 theorem regularNeighborhood_inter_domain
    (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) :
    (D.carrier : Set (Space n)) ∩ regularNeighborhood D.carrier a =
      (D.carrier : Set (Space n)) ∩ {x | a x ≠ 0} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, regularNeighborhood_nonzero_inside D.carrier a hx.1 hx.2⟩
  · intro hx
    exact ⟨hx.1, mem_regularNeighborhood_of_continuous_closure D a ha (subset_closure hx.1) hx.2⟩

 def accessibleFrom (Ω : Set (Space n)) (a : Space n → Space n) (x₀ : Space n) : Set (Space n) :=
  connectedComponentIn (regularNeighborhood Ω a) x₀

 theorem accessibleFrom_isOpen (Ω : Set (Space n)) (a : Space n → Space n) (x₀ : Space n) :
    IsOpen (accessibleFrom Ω a x₀) := (isOpen_regularNeighborhood Ω a).connectedComponentIn

 theorem accessibleFrom_isPreconnected (Ω : Set (Space n)) (a : Space n → Space n) (x₀ : Space n) :
    IsPreconnected (accessibleFrom Ω a x₀) := isPreconnected_connectedComponentIn

 theorem accessibleFrom_subset (Ω : Set (Space n)) (a : Space n → Space n) (x₀ : Space n) :
    accessibleFrom Ω a x₀ ⊆ regularNeighborhood Ω a := connectedComponentIn_subset _ _

 theorem exists_exterior_anchor_ball (Ω : Set (Space n)) (a : Space n → Space n)
    (x₀ : Space n) (hx : x₀ ∉ closure Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ accessibleFrom Ω a x₀ ∧ ball x₀ r ⊆ Ωᶜ := by
  have hxreg := mem_regularNeighborhood_of_exterior Ω a hx
  have hxcomp : x₀ ∈ accessibleFrom Ω a x₀ := mem_connectedComponentIn hxreg
  have ho : IsOpen (accessibleFrom Ω a x₀ ∩ (closure Ω)ᶜ) :=
    (accessibleFrom_isOpen Ω a x₀).inter isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ⟨hxcomp, hx⟩)
  refine ⟨r, hr, fun y hy => (hb hy).1, ?_⟩
  intro y hy hyΩ
  exact (hb hy).2 (subset_closure hyΩ)

end WeightedCalderon.Accessibility

end
