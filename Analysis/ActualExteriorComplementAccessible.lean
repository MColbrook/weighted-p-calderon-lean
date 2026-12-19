module
public import AccessibleUnion
/-! Every point outside the closed original domain is genuinely
exterior-accessible, regardless of the arbitrary exterior values of a.
The existing positive-band neighborhood is vacuous inside an exterior
ball; a point belongs to its own actual connected component.
Codex AI; existing actual accessibility/topology proofs, Mathlib
component membership and attributed upstream notices are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Accessibility
open Set
open WeightedCalderon.WeakProblem
set_option autoImplicit false
variable {n : ℕ}

theorem complement_closure_subset_exteriorAccessible
    (Ω : Set (Space n)) (a : Space n → Space n) :
    (closure Ω)ᶜ ⊆ exteriorAccessible Ω a := by
  intro x hx
  exact ⟨x, hx, mem_connectedComponentIn
    (mem_regularNeighborhood_of_exterior Ω a hx)⟩

end WeightedCalderon.Accessibility
