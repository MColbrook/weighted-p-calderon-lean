module

public import LocalCutoffProduct
public import TestConjugationCoercivity

/-!
# Actual L2 distributional conjugation, without differentiating the unknown

For Tstar=exp(-Psi) Pstar exp(Psi), multiplication of the original L2
unknown and forcing by exp(-Psi) gives the true Pstar equation. All
products are actual bounded-class products, represented by smooth compact
weights agreeing with the exponential on the domain.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CompactTest WeightedCalderon.WeakProblem

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem original_adjoint_equation_of_conjugated_L2
    (Psi : Space n → ℝ) (hPsi : ContDiff ℝ ∞ Psi)
    (ψminus : NativeTest n) (hminus : ∀ x ∈ Ω, ψminus.toFun x = Real.exp (-Psi x))
    (Pstar : Module.End ℝ (SmoothTest Ω)) (u f : LocalL2 Ω)
    (heq : ∀ φ : SmoothTest Ω,
      (∫ x, u x * exponentialConjugation Psi hPsi Pstar φ x
        ∂volume.restrict (Ω : Set (Space n))) =
        ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n))) :
    ∀ φ : SmoothTest Ω,
      (∫ x, localTestMultiplier ψminus u x * Pstar φ x ∂volume.restrict (Ω : Set (Space n))) =
        ∫ x, localTestMultiplier ψminus f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  intro φ
  let η := exponentialMultiplier (-Psi) hPsi.neg φ
  have hcanon : exponentialConjugation Psi hPsi Pstar η =
      exponentialMultiplier (-Psi) hPsi.neg (Pstar φ) := by
    rw [exponentialConjugation_apply]
    dsimp only [η]
    rw [exponentialMultiplier_apply_inverse]
  have ht := heq η
  rw [hcanon] at ht
  calc
    _ = ∫ x, u x * exponentialMultiplier (-Psi) hPsi.neg (Pstar φ) x
        ∂volume.restrict (Ω : Set (Space n)) := by
      apply integral_congr_ae
      filter_upwards [localTestMultiplier_ae ψminus u, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hminus x hxΩ]
      change (Real.exp (-Psi x) * u x) * Pstar φ x = u x * (Real.exp (-Psi x) * Pstar φ x)
      ring
    _ = ∫ x, f x * η x ∂volume.restrict (Ω : Set (Space n)) := ht
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [localTestMultiplier_ae ψminus f, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, hminus x hxΩ]
      change f x * (Real.exp (-Psi x) * φ x) = (Real.exp (-Psi x) * f x) * φ x
      ring

theorem localTestMultiplier_exp_inverse
    (Psi : Space n → ℝ) (ψminus ψplus : NativeTest n)
    (hminus : ∀ x ∈ Ω, ψminus.toFun x = Real.exp (-Psi x))
    (hplus : ∀ x ∈ Ω, ψplus.toFun x = Real.exp (Psi x)) (u : LocalL2 Ω) :
    localTestMultiplier ψplus (localTestMultiplier ψminus u) = u := by
  apply Lp.ext
  filter_upwards [localTestMultiplier_ae ψplus (localTestMultiplier ψminus u),
    localTestMultiplier_ae ψminus u, ae_restrict_mem Ω.isOpen.measurableSet] with x hp hm hx
  rw [hp, hm, hplus x hx, hminus x hx]
  rw [← mul_assoc, ← Real.exp_add]
  simp

end WeightedCalderon.Friedrichs
