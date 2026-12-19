module
public import RelativeAffineGradientInterpolation
import Mathlib.Tactic
/-! Genuine unknown-gradient floor from actual affine approximation.
Codex AI. The lower bound concerns the given affine datum; the
unknown derivative floor is proved using actual relative interpolation.
The tolerance precedes every function, affine map, center, radius and amplitude.
No PDE regularity or value-to-gradient implication without Holder is assumed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem exists_uniform_affine_approximation_gradient_floor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C a : ℝ≥0) (ha : 0<a) (aDatum : ℝ) (haDatum : 0<aDatum) :
    ∃ η : ℝ,0<η ∧
      ∀ (u : E → ℝ) (φ : E →L[ℝ] ℝ) (c : ℝ) (x : E)
        (R M : ℝ) (hR : 0<R) (hM : 0<M),
      (∀ z∈ball x R,DifferentiableAt ℝ u z) →
      HolderOnWith (NNReal.mk ((C : ℝ)*M/R^(a : ℝ)) (by positivity))
        a (fderiv ℝ u) (ball x R) →
      (∀ z∈ball x R,‖u z - c - φ (z - x)‖≤η*M*R) →
      aDatum*M≤‖φ‖ → (aDatum/2)*M≤‖fderiv ℝ u x‖ := by
  obtain ⟨η,hη,hInterp⟩ :=
    exists_uniform_relative_affine_gradient_tolerance (E := E)
      C a ha (aDatum/2) (by positivity)
  refine ⟨η,hη,?_⟩
  intro u φ c x R M hR hM hDiff hHolder hValue hDatum
  have hError := hInterp u φ c x R M hR hM hDiff hHolder hValue
  have hNorm : ‖φ‖≤‖fderiv ℝ u x - φ‖+‖fderiv ℝ u x‖ := by
    calc
      _ = ‖(φ - fderiv ℝ u x)+fderiv ℝ u x‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ - fderiv ℝ u x‖+‖fderiv ℝ u x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev φ (fderiv ℝ u x)]
  nlinarith only [hDatum,hError,hNorm]

end WeightedCalderon.CriticalRegularity
