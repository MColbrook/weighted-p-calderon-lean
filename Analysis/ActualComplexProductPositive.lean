module
public import ActualComplexCompactTestCalculus
public import ProductEllipticEstimate
/-! Literal complexification of the accepted H_h=productPositive, retaining
the same real and imaginary operators and the actual fast coefficient.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def actualComplexProductPositive (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) : TestFunction Ω ℂ (⊤ : ℕ∞) :=
  actualComplexTestOfRealPair
    (productPositive h b I k hk (TestFunction.postcompCLM Complex.reCLM v))
    (productPositive h b I k hk (TestFunction.postcompCLM Complex.imCLM v))

theorem actualComplexProductPositive_re (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM Complex.reCLM (actualComplexProductPositive h b I k hk v) =
      productPositive h b I k hk (TestFunction.postcompCLM Complex.reCLM v) :=
  actualComplexTestOfRealPair_re _ _

theorem actualComplexProductPositive_im (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM Complex.imCLM (actualComplexProductPositive h b I k hk v) =
      productPositive h b I k hk (TestFunction.postcompCLM Complex.imCLM v) :=
  actualComplexTestOfRealPair_im _ _

theorem actualComplexProductPositive_literal (h : ℝ) (b : Fin n) (I : Finset (Fin n))
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    actualComplexProductPositive h b I k hk v =
      (-h^2) • actualComplexCoordinateTestDerivative b
        (actualComplexCoordinateTestDerivative b v) +
      actualComplexTestMultiplier (fastCoefficient k h b)
        (fastCoefficient_contDiff k hk h b)
        ((-h^2) • ∑ j ∈ I, actualComplexCoordinateTestDerivative j
          (actualComplexCoordinateTestDerivative j v)) := by
  apply actualComplexTest_eq_of_projections
  · rw [actualComplexProductPositive_re]
    simp [productPositive_apply,positiveFlatLaplacian_apply,
      actualComplexTestMultiplier_projection,actualComplexCoordinateTestDerivative_projection,
      fastMultiplier]
  · rw [actualComplexProductPositive_im]
    simp [productPositive_apply,positiveFlatLaplacian_apply,
      actualComplexTestMultiplier_projection,actualComplexCoordinateTestDerivative_projection,
      fastMultiplier]

end WeightedCalderon.CompactTest
end
