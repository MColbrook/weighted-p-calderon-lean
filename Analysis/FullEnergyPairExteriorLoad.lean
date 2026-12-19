module
public import ExteriorFullEnergyPairSource
/-! Exterior-only loads in the SAME full energy inverse.
The equality follows from its all-pair equation and uniqueness. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
theorem fullEnergyPairSource_exterior_load_eq
    (B : X→L[ℝ]StrongDual ℝ X) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ]Y) (hB : IsCoercive B) (ell : StrongDual ℝ X) :
    fullEnergyPairSource B M L hB (ell.comp (ContinuousLinearMap.fst ℝ X M))=
      coerciveExtendedSource B M L hB ell := by
  symm
  apply fullEnergyPairSource_unique B M L hB
  intro test
  exact coerciveExtendedSource_equation B M L hB ell test
end WeightedCalderon.ExteriorHilbert
