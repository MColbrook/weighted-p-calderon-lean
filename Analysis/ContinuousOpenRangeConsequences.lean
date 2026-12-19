module
public import NativeClassicalGradientRanges
public import ContinuousOpenRange

/-! The actual classical gradient of a C1 scalar is continuous on its true open
core, and an AE range on an open subset gives the same pointwise range and its
literal oscillation. All measures and set inclusions are explicit.
Codex AI; Mathlib Riesz and open-positive-volume
uniqueness proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem actual_continuousOn_gradient_of_C1_open_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) (O : Set E) (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O) :
    ContinuousOn (gradient u) O := by
  have hD := hu.continuousOn_fderiv_of_isOpen hO (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hD

theorem actual_open_pointwise_range_and_oscillation_of_ae
    {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (O D : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O) (hOD : O ⊆ D)
    (g : EuclideanSpace ℝ (Fin n) → F) (hG : ContinuousOn g O) (d : F) (δ : ℝ)
    (hAE : ∀ᵐ x ∂volume.restrict D, x ∈ O → ‖g x-d‖ ≤ δ) :
    (∀ x ∈ O, ‖g x-d‖ ≤ δ) ∧
    ∀ x ∈ O, ∀ y ∈ O, ‖g x-g y‖ ≤ 2*δ := by
  have hb := continuousOn_open_norm_bound_of_ae O D hO hOD g hG d δ hAE
  refine ⟨hb,?_⟩
  intro x hx y hy
  calc
    ‖g x-g y‖ = ‖(g x-d)-(g y-d)‖ := congrArg norm (by abel)
    _ ≤ ‖g x-d‖+‖g y-d‖ := norm_sub_le _ _
    _ ≤ δ+δ := add_le_add (hb x hx) (hb y hy)
    _ = 2*δ := by ring

end WeightedCalderon.CriticalRegularity
