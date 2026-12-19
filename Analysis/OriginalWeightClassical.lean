module

public import ClassicalNoncriticalEquation

/-!
# Match back to the original local weight with the literal classical equation

This exposes the strong divergence equation in source Theorem 1.2 after the
actual exp(c)-weighted solution has been constructed on the corrected domain.
Only equality of weights on the fixed physical neighbourhood is needed;
the original weight is assumed smooth only there.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem classical_noncritical_original_weight_restrict (p : ℝ)
    (U V : TopologicalSpace.Opens (Space (n + 2)))
    (hUV : (U : Set (Space (n + 2))) ⊆ (V : Set (Space (n + 2))))
    (c γ w : Space (n + 2) → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ (U : Set (Space (n + 2))))
    (hmatch : ∀ x ∈ U, Real.exp (c x) = γ x)
    (hw : ContDiffOn ℝ ∞ w (V : Set (Space (n + 2))))
    (hne : ∀ x ∈ V, gradient w x ≠ 0)
    (heq : ∀ φ : SmoothTest V,
      (∫ x : Space (n + 2), ⟪flux p (Real.exp (c x)) (gradient w x),
        gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0) :
    ContDiffOn ℝ ∞ w (U : Set (Space (n + 2))) ∧
      (∀ x ∈ U, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ U, (∑ i : Fin (n + 2), PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      ∀ φ : SmoothTest U,
        (∫ x : Space (n + 2), ⟪flux p (γ x) (gradient w x),
          gradient (φ : Space (n + 2) → ℝ) x⟫_ℝ) = 0 := by
  obtain ⟨hwU, hneU, hweakU⟩ := smooth_noncritical_original_weight_restrict
    p U V hUV c γ w hmatch hw hne heq
  exact ⟨hwU, fun x hx => norm_pos_iff.mpr (hneU x hx),
    classical_weighted_pLaplace_eq_zero_of_smooth_noncritical U p γ w hγ hwU hneU hweakU,
    hweakU⟩


end WeightedCalderon.Nonlinear
