module
public import ActualComplexCompactTestCalculus
/-! The full complex Fourier fiber is the literal -h^2 d_2^2+mu*k operator.
Complexification is proved equal to actual complex coordinate derivatives and
pointwise real multiplication; no operator-reading certificate. D118,
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : TopologicalSpace.Opens (Space 1)}

def actualComplexOneDimensionalFourierFiber
    (h μ : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) : TestFunction Ω ℂ (⊤ : ℕ∞) :=
  actualComplexTestOfRealPair
    (actualOneDimensionalFourierFiber h μ k hk
      (TestFunction.postcompCLM Complex.reCLM v))
    (actualOneDimensionalFourierFiber h μ k hk
      (TestFunction.postcompCLM Complex.imCLM v))

theorem actualComplexOneDimensionalFourierFiber_re
    (h μ : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM Complex.reCLM
      (actualComplexOneDimensionalFourierFiber h μ k hk v)=
    actualOneDimensionalFourierFiber h μ k hk
      (TestFunction.postcompCLM Complex.reCLM v) :=
  actualComplexTestOfRealPair_re _ _

theorem actualComplexOneDimensionalFourierFiber_im
    (h μ : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM Complex.imCLM
      (actualComplexOneDimensionalFourierFiber h μ k hk v)=
    actualOneDimensionalFourierFiber h μ k hk
      (TestFunction.postcompCLM Complex.imCLM v) :=
  actualComplexTestOfRealPair_im _ _

theorem actualComplexOneDimensionalFourierFiber_literal
    (h μ : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    actualComplexOneDimensionalFourierFiber h μ k hk v=
      (-h^2) • actualComplexCoordinateTestDerivative 0
        (actualComplexCoordinateTestDerivative 0 v)+
      μ • actualComplexTestMultiplier k hk v := by
  apply actualComplexTest_eq_of_projections
  · rw [actualComplexOneDimensionalFourierFiber_re]
    simp only [map_add,map_smul,
      actualComplexCoordinateTestDerivative_projection,
      actualComplexTestMultiplier_projection]
    rfl
  · rw [actualComplexOneDimensionalFourierFiber_im]
    simp only [map_add,map_smul,
      actualComplexCoordinateTestDerivative_projection,
      actualComplexTestMultiplier_projection]
    rfl

end WeightedCalderon.CompactTest
end
