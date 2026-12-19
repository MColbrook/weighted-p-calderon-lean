module

public import HilbertBoundaryForm

/-! Real polarization for actual bounded symmetric boundary operators.
Equality of every self-pairing determines every mixed pairing and hence
both nested continuous linear maps. The elementary proof uses their
actual linearity; no polarization conclusion is an assumed field.
-/

@[expose] public section

namespace WeightedCalderon.HilbertBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem eq_of_symmetric_diagonal_eq
    (B C : X →L[ℝ] StrongDual ℝ X)
    (hB : ∀ x y, B x y = B y x) (hC : ∀ x y, C x y = C y x)
    (hdiag : ∀ x, B x x = C x x) : B = C := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  have h := hdiag (x + y)
  simp only [map_add, ContinuousLinearMap.add_apply] at h
  rw [hB y x, hC y x] at h
  linarith [hdiag x, hdiag y]

end WeightedCalderon.HilbertBoundary
