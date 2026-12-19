module
public import DensePhysicalPolarization
/-! The proved dense diagonal argument needs NO topology or norm on its
indexing family. In particular its indices may be genuine LF compact tests.
This generalizes the existing NormedSpace-index version without editing it.
Proof reused with attribution from DensePhysicalPolarization (Codex AI,
Mathlib closed equalizer/density and actual real polarization). New Codex AI. -/
@[expose] public section
namespace WeightedCalderon.HilbertBoundary
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem eq_of_symmetric_diagonal_eq_on_arbitrary_denseRange
    (B C : X →L[ℝ] StrongDual ℝ X)
    (hB : ∀ x y,B x y=B y x) (hC : ∀ x y,C x y=C y x)
    (I : Y → X) (hI : DenseRange I)
    (hdiag : ∀ y,B (I y) (I y)=C (I y) (I y)) : B=C := by
  apply eq_of_symmetric_diagonal_eq B C hB hC
  have hClosed : IsClosed {x | B x x=C x x} :=
    isClosed_eq (B.continuous.clm_apply continuous_id)
      (C.continuous.clm_apply continuous_id)
  have hRange : Set.range I⊆{x | B x x=C x x} := by
    rintro x ⟨y,rfl⟩
    exact hdiag y
  intro x
  exact closure_minimal hRange hClosed (hI x)

end WeightedCalderon.HilbertBoundary
