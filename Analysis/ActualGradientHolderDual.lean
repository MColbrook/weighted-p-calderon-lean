module
public import NativeClassicalGradientRanges
public import HolderDerivativeComposition

/-! The true Riesz isometry transports a classical gradient Holder bound to the
actual Frechet derivative, with identical exponent and constant. This identity
uses the actual total gradient definition, not an assumed jet identification.
Codex AI; Mathlib Riesz norm preservation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem actual_holderOn_fderiv_of_holder_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) (S : Set E) (C a : ℝ≥0)
    (hHolder : HolderOnWith C a (gradient u) S) :
    HolderOnWith C a (fderiv ℝ u) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have he : ‖fderiv ℝ u x-fderiv ℝ u y‖ = ‖gradient u x-gradient u y‖ := by
    change ‖fderiv ℝ u x-fderiv ℝ u y‖ =
      ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)-
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u y)‖
    rw [←map_sub,(InnerProductSpace.toDual ℝ E).symm.norm_map]
  rw [he]
  simpa only [dist_eq_norm] using hHolder.dist_le hx hy

end WeightedCalderon.CriticalRegularity
