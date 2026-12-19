module
public import ActualPartialAngularFourierParameterDerivative
public import ActualPartialAngularFourierTestFunction
public import ActualComplexOneDimensionalFourierFiberEstimates
/-! Every actual transverse Fourier slice is a genuine compact smooth complex
one-dimensional test. Its first and second derivatives are literal transforms
of the original remaining-coordinate derivatives. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι
local notation "B" => Space 1

def actualTransverseFourierFiberTest
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    TestFunction (⊤ : TopologicalSpace.Opens B) ℂ (⊤ : ℕ∞) :=
  actualPartialAngularFourierTestFunction f hf hc ξ

theorem actualTransverseFourierFiberTest_apply
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) (p : B) :
    actualTransverseFourierFiberTest f hf hc ξ p = actualPartialAngularFourier f p ξ := rfl

theorem actualTransverseFourierFiberTest_first
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) (p : B) :
    actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ) p =
      actualPartialAngularFourier
        (fun q => fderiv ℝ f q (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)) p ξ := by
  rw [actualComplexCoordinateTestDerivative_apply]
  exact actualPartialAngularFourier_parameter_lineDeriv f hf hc p _ ξ

theorem actualTransverseFourierFiberTest_second
    (f : B × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) (p : B) :
    actualComplexCoordinateTestDerivative 0
      (actualComplexCoordinateTestDerivative 0 (actualTransverseFourierFiberTest f hf hc ξ)) p =
      actualPartialAngularFourier
        (fun q => fderiv ℝ
          (fun r => fderiv ℝ f r (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)) q
            (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)) p ξ := by
  let e : B := EuclideanSpace.basisFun (Fin 1) ℝ 0
  rw [actualComplexCoordinateTestDerivative_apply]
  have heq : (actualComplexCoordinateTestDerivative 0
      (actualTransverseFourierFiberTest f hf hc ξ) : B → ℂ) =
      (fun q => fderiv ℝ (fun r => actualPartialAngularFourier f r ξ) q e) := by
    funext q
    exact actualComplexCoordinateTestDerivative_apply 0 _ q
  rw [heq]
  exact actualPartialAngularFourier_parameter_second f hf hc p e e ξ

end WeightedCalderon.TransverseFourier
end
