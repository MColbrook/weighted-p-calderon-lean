module

public import TestConjugation
public import ProductEllipticEstimate

/-! Transporting genuine compact-test coercivity through actual exponential weights. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem toL2_exponentialMultiplier_norm_le (f : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x ∈ Ω, |Real.exp (f x)| ≤ B) (φ : SmoothTest Ω) :
    ‖toL2 (exponentialMultiplier f hf φ)‖ ≤ B * ‖toL2 φ‖ :=
  toL2_multiplier_norm_le (fun x => Real.exp (f x)) hf.exp B hB hbound φ

theorem exponentialMultiplier_apply_inverse (f : Space n → ℝ)
    (hf : ContDiff ℝ ∞ f) (φ : SmoothTest Ω) :
    exponentialMultiplier f hf (exponentialMultiplier (-f) hf.neg φ) = φ := by
  exact congrArg (fun S : Module.End ℝ (SmoothTest Ω) => S φ)
    (exponentialMultiplier_mul_neg f hf)

theorem exponentialConjugation_coercivity_transfer
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (T : Module.End ℝ (SmoothTest Ω)) (B1 B2 C : ℝ)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hC : 0 ≤ C)
    (hweight : ∀ x ∈ Ω, |Real.exp (f x)| ≤ B1)
    (hinverse_weight : ∀ x ∈ Ω, |Real.exp (-f x)| ≤ B2)
    (hconjugate : ∀ φ : SmoothTest Ω,
      ‖toL2 φ‖ ≤ C * ‖toL2 (exponentialConjugation f hf T φ)‖)
    (φ : SmoothTest Ω) :
    ‖toL2 φ‖ ≤ (B1 * C * B2) * ‖toL2 (T φ)‖ := by
  let η := exponentialMultiplier (-f) hf.neg φ
  have he : exponentialConjugation f hf T η =
      exponentialMultiplier (-f) hf.neg (T φ) := by
    rw [exponentialConjugation_apply]
    dsimp only [η]
    rw [exponentialMultiplier_apply_inverse]
  calc
    ‖toL2 φ‖ = ‖toL2 (exponentialMultiplier f hf η)‖ := by
      rw [show exponentialMultiplier f hf η = φ from
        exponentialMultiplier_apply_inverse f hf φ]
    _ ≤ B1 * ‖toL2 η‖ := toL2_exponentialMultiplier_norm_le f hf B1 hB1 hweight η
    _ ≤ B1 * (C * ‖toL2 (exponentialConjugation f hf T η)‖) :=
      mul_le_mul_of_nonneg_left (hconjugate η) hB1
    _ = (B1 * C) * ‖toL2 (exponentialMultiplier (-f) hf.neg (T φ))‖ := by rw [he]; ring
    _ ≤ (B1 * C) * (B2 * ‖toL2 (T φ)‖) :=
      mul_le_mul_of_nonneg_left
        (toL2_exponentialMultiplier_norm_le (-f) hf.neg B2 hB2 hinverse_weight (T φ))
        (mul_nonneg hB1 hC)
    _ = _ := by ring


end

end WeightedCalderon.CompactTest
