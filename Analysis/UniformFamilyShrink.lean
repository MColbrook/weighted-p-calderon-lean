module

public import UniformEllipticFamily

/-! Restrict an actual coefficient family to a smaller positive parameter interval.
No mathematical coefficient or budget changes. Author: Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

variable {n : ℕ}

def shrinkUniformEllipticFamily (W : UniformEllipticFamily n) (r : ℝ)
    (hr : 0 < r) (hrW : r ≤ W.radius) : UniformEllipticFamily n :=
  let lift : SmallParameter r → SmallParameter W.radius := fun s ↦ ⟨s, s.property.1, s.property.2.trans hrW⟩
  { radius := r
    radius_pos := hr
    radius_le_one := hrW.trans W.radius_le_one
    floor := W.floor
    floor_pos := W.floor_pos
    budget := W.budget
    budget_nonneg := W.budget_nonneg
    cap := W.cap
    cap_nonneg := W.cap_nonneg
    coefficient := fun s ↦ W.coefficient (lift s)
    smooth := fun s ↦ W.smooth (lift s)
    graph := fun s ↦ W.graph (lift s)
    graph_rows := fun s ↦ W.graph_rows (lift s)
    jets := fun s ↦ W.jets (lift s)
    jets_rows := fun s ↦ W.jets_rows (lift s)
    lipschitz := fun s ↦ W.lipschitz (lift s)
    lipschitz_spec := fun s ↦ W.lipschitz_spec (lift s)
    lipschitz_bound := fun s ↦ W.lipschitz_bound (lift s)
    base_bound := fun s ↦ W.base_bound (lift s)
    graph_bound := fun s ↦ W.graph_bound (lift s)
    elliptic := fun s ↦ W.elliptic (lift s)
    scaled_jets := fun s ↦ W.scaled_jets (lift s) }

end WeightedCalderon.Friedrichs
