module

public import PhysicalPolarization

/-! Equality of actual symmetric bounded boundary forms on a dense set of
self-pairings determines the full physical operator. Continuity closes the
diagonal equality set, then real polarization supplies mixed pairings.
-/

@[expose] public section

namespace WeightedCalderon.HilbertBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem eq_of_symmetric_diagonal_eq_on_denseRange
    (B C : X →L[ℝ] StrongDual ℝ X)
    (hB : ∀ x y, B x y = B y x) (hC : ∀ x y, C x y = C y x)
    (I : Y → X) (hI : DenseRange I) (hdiag : ∀ y, B (I y) (I y) = C (I y) (I y)) : B = C := by
  apply eq_of_symmetric_diagonal_eq B C hB hC
  have hclosed : IsClosed {x | B x x = C x x} :=
    isClosed_eq (B.continuous.clm_apply continuous_id) (C.continuous.clm_apply continuous_id)
  have hsub : Set.range I ⊆ {x | B x x = C x x} := by
    rintro x ⟨y, rfl⟩
    exact hdiag y
  intro x
  exact closure_minimal hsub hclosed (hI x)

end WeightedCalderon.HilbertBoundary
