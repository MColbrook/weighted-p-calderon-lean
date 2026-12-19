module

public import BoundaryExteriorAccessibility

/-! The manuscript's union of actual regular components joined to a
noncritical boundary patch is defined literally by a component closure
meeting that patch. It is open and is contained in the actual
exterior-accessible union, by the proved smooth-boundary geometry.
This is the topology bridge needed to retain the source's full domain
for compact source reconstruction, including multiple regular components.
Continuity of the fixed background on closure Omega remains explicit.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.Accessibility

open MeasureTheory Filter Set Metric
open WeightedCalderon.WeakProblem
open scoped Topology

variable {n : ℕ}

 def boundaryJoinedRegular (Ω : Set (Space n)) (a : Space n → Space n)
    (Γ : Set (Space n)) : Set (Space n) :=
  {z | ∃ x : Space n, z ∈ connectedComponentIn (Ω ∩ {y | a y ≠ 0}) x ∧
    ∃ b ∈ Γ, b ∈ closure (connectedComponentIn (Ω ∩ {y | a y ≠ 0}) x)}

 theorem boundaryJoinedRegular_subset_regular
    (Ω : Set (Space n)) (a : Space n → Space n) (Γ : Set (Space n)) :
    boundaryJoinedRegular Ω a Γ ⊆ Ω ∩ {y | a y ≠ 0} := by
  rintro z ⟨x,hzx,_⟩
  exact connectedComponentIn_subset _ _ hzx

 theorem regularInterior_isOpen (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) :
    IsOpen ((D.carrier : Set (Space n)) ∩ {x | a x ≠ 0}) := by
  rw [← regularNeighborhood_inter_domain D a ha]
  exact D.carrier.isOpen.inter (isOpen_regularNeighborhood D.carrier a)

 theorem boundaryJoinedRegular_isOpen (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) (Γ : Set (Space n)) :
    IsOpen (boundaryJoinedRegular D.carrier a Γ) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨x,hzx,b,hb,hbcl⟩
  refine ⟨connectedComponentIn ((D.carrier : Set (Space n)) ∩ {y | a y ≠ 0}) x, ?_,
    (regularInterior_isOpen D a ha).connectedComponentIn,hzx⟩
  intro w hw
  exact ⟨x,hw,b,hb,hbcl⟩

 theorem boundaryJoinedRegular_subset_exteriorAccessible
    {m : ℕ} (D : SmoothBoundedDomain (m + 1))
    (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (Γ : Set (Space (m + 1)))
    (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m + 1))))
    (hne : ∀ b ∈ Γ, a b ≠ 0) :
    boundaryJoinedRegular D.carrier a Γ ⊆ exteriorAccessible D.carrier a := by
  rintro z ⟨x,hzx,b,hb,hbcl⟩
  exact regular_component_joined_boundary_accessible D a ha
    (connectedComponentIn ((D.carrier : Set (Space (m + 1))) ∩ {y | a y ≠ 0}) x)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    b (hΓ hb) hbcl (hne b hb) hzx

 theorem exists_compact_boundary_joined_window
    {m : ℕ} (D : SmoothBoundedDomain (m + 1))
    (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (Γ : Set (Space (m + 1)))
    (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m + 1))))
    (hne : ∀ b ∈ Γ, a b ≠ 0)
    (K : Set (Space (m + 1))) (hK : IsCompact K)
    (hKR : K ⊆ boundaryJoinedRegular D.carrier a Γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (Space (m + 1)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ boundaryJoinedRegular D.carrier a Γ ∧
      ∀ y ∈ (D.carrier : Set (Space (m + 1))) ∩ V, δ ≤ ‖a y‖ := by
  obtain ⟨δ,hδ,O,hO,hKO,hband⟩ := exists_uniform_regular_band_neighborhood D.carrier a K hK
    (hKR.trans ((boundaryJoinedRegular_subset_exteriorAccessible D a ha Γ hΓ hne).trans
      (exteriorAccessible_subset_regularNeighborhood D.carrier a)))
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK
    ((boundaryJoinedRegular_isOpen D a ha Γ).inter hO) (fun x hx => ⟨hKR hx,hKO hx⟩)
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  refine ⟨δ,hδ,interior L,isOpen_interior,hKL,
    hL.of_isClosed_subset isClosed_closure hcl, fun x hx => (hLU (hcl hx)).1, ?_⟩
  intro y hy
  exact hband y ⟨hy.1,(hLU (interior_subset hy.2)).2⟩

end WeightedCalderon.Accessibility

end
