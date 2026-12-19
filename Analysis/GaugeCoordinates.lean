module

public import LinearizedConductivityMetric
public import Proof.CalderonN.Piola
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Actual coordinate matrices of DJ, composition and Hilbert adjoints

These identify the actual derivative maps with their coordinate matrices;
no Jacobian action or transpose formula is supplied as a certificate.
Author: Codex AI. Reuses Mathlib adjoints and the
attributed OpenAICalderon coordinateMatrix action/composition proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem coordinateMatrix_adjoint (D : Space n →L[ℝ] Space n) :
    CalderonN.coordinateMatrix D.adjoint = (CalderonN.coordinateMatrix D)ᵀ := by
  ext i j
  simp only [CalderonN.coordinateMatrix_apply, Matrix.transpose_apply]
  have he := D.adjoint_inner_left (CalderonN.axis i) (CalderonN.axis j)
  simpa only [CalderonN.axis, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, one_mul, mul_one, starRingEnd_apply, star_trivial] using he

theorem coordinateMatrix_smul (t : ℝ) (D : Space n →L[ℝ] Space n) :
    CalderonN.coordinateMatrix (t • D) = t • CalderonN.coordinateMatrix D := by
  ext i j
  simp only [CalderonN.coordinateMatrix_apply, ContinuousLinearMap.smul_apply,
    Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]

theorem coordinateMatrix_injective : Function.Injective
    (CalderonN.coordinateMatrix : (Space n →L[ℝ] Space n) → CalderonN.Mat n) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro v
  ext i
  have he := congrArg (fun M : CalderonN.Mat n ↦ (M *ᵥ (fun j ↦ v j)) i) h
  change (CalderonN.coordinateMatrix A *ᵥ (fun j ↦ v j)) i =
    (CalderonN.coordinateMatrix B *ᵥ (fun j ↦ v j)) i at he
  simpa only [CalderonN.coordinateMatrix_mulVec] using he

theorem linearizedConductivity_eq_coordinateMatrix (p : ℝ) (γ : Space n → ℝ)
    (a : Space n → Space n) (x : Space n) :
    linearizedConductivity p γ a x = CalderonN.coordinateMatrix (fluxDerivative p (γ x) (a x)) := by
  ext i j
  exact (CalderonN.coordinateMatrix_apply _ i j).symm

theorem fluxDerivative_pushforward_of_matrix (p γ₁ γ₂ q : ℝ)
    (D : Space n →L[ℝ] Space n) (a₁ a₂ : Space n)
    (h : CalderonN.coordinateMatrix (fluxDerivative p γ₁ a₁) =
      q • (CalderonN.coordinateMatrix D * CalderonN.coordinateMatrix (fluxDerivative p γ₂ a₂) *
        (CalderonN.coordinateMatrix D)ᵀ)) :
    ∀ v : Space n, fluxDerivative p γ₁ a₁ v = q • D (fluxDerivative p γ₂ a₂ (D.adjoint v)) := by
  have he : CalderonN.coordinateMatrix (fluxDerivative p γ₁ a₁) =
      CalderonN.coordinateMatrix (q • D.comp ((fluxDerivative p γ₂ a₂).comp D.adjoint)) := by
    rw [coordinateMatrix_smul, CalderonN.coordinateMatrix_comp, CalderonN.coordinateMatrix_comp,
      coordinateMatrix_adjoint]
    simpa only [Matrix.mul_assoc] using h
  have hc := coordinateMatrix_injective he
  intro v
  simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply] using
    congrArg (fun L : Space n →L[ℝ] Space n ↦ L v) hc

end WeightedCalderon.ConductivityMetric
