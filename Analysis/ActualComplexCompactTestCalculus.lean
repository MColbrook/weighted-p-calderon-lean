module
public import ActualComplexCompactTestRealPair
public import ActualOneDimensionalFourierFiberEstimates
/-! True complex compact-test coordinate differentiation and smooth real
multiplication. Real/imaginary projections commute with the actual Frechet
derivative, so complexification retains the literal Fourier-fiber operator.
Codex AI; Mathlib genuine test-function calculus is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def actualComplexCoordinateTestDerivative (i : Fin n) :
    TestFunction Ω ℂ (⊤ : ℕ∞) →L[ℝ] TestFunction Ω ℂ (⊤ : ℕ∞) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem actualComplexCoordinateTestDerivative_apply (i : Fin n)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (x : Space n) :
    actualComplexCoordinateTestDerivative i v x=
      fderiv ℝ (v : Space n→ℂ) x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [actualComplexCoordinateTestDerivative,
    TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

theorem actualComplexCoordinateTestDerivative_projection
    (i : Fin n) (T : ℂ→L[ℝ]ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM T (actualComplexCoordinateTestDerivative i v)=
      coordinateTestDerivative i (TestFunction.postcompCLM T v) := by
  ext x
  change T (actualComplexCoordinateTestDerivative i v x)=_
  rw [actualComplexCoordinateTestDerivative_apply,
    coordinateTestDerivative_apply,derivative_apply]
  change T (fderiv ℝ (v : Space n→ℂ) x
    (EuclideanSpace.basisFun (Fin n) ℝ i))=
    fderiv ℝ (fun y : Space n => T (v y)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)
  have h := T.hasFDerivAt.comp x
    ((v.contDiff.differentiable (by simp) x).hasFDerivAt)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply] using!
    (congrArg (fun D : Space n→L[ℝ]ℝ =>
      D (EuclideanSpace.basisFun (Fin n) ℝ i)) h.fderiv).symm

def actualComplexTestMultiplier (k : Space n→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) : TestFunction Ω ℂ (⊤ : ℕ∞) :=
  actualComplexTestOfRealPair
    (multiplier k hk (TestFunction.postcompCLM Complex.reCLM v))
    (multiplier k hk (TestFunction.postcompCLM Complex.imCLM v))

theorem actualComplexTestMultiplier_apply
    (k : Space n→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (x : Space n) :
    actualComplexTestMultiplier k hk v x=k x • v x := by
  apply Complex.ext <;>
    simp [actualComplexTestMultiplier,actualComplexTestOfRealPair,mul_comm]

theorem actualComplexTestMultiplier_projection
    (k : Space n→ℝ) (hk : ContDiff ℝ ∞ k)
    (T : ℂ→L[ℝ]ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    TestFunction.postcompCLM T (actualComplexTestMultiplier k hk v)=
      multiplier k hk (TestFunction.postcompCLM T v) := by
  ext x
  change T (actualComplexTestMultiplier k hk v x)=k x*T (v x)
  rw [actualComplexTestMultiplier_apply,map_smul]
  rfl

theorem actualComplexTest_eq_of_projections
    (v w : TestFunction Ω ℂ (⊤ : ℕ∞))
    (hRe : TestFunction.postcompCLM Complex.reCLM v=
      TestFunction.postcompCLM Complex.reCLM w)
    (hIm : TestFunction.postcompCLM Complex.imCLM v=
      TestFunction.postcompCLM Complex.imCLM w) : v=w :=
  (actualComplexTestOfRealPair_reconstruction v).symm.trans
    ((congrArg₂ actualComplexTestOfRealPair hRe hIm).trans
      (actualComplexTestOfRealPair_reconstruction w))

end WeightedCalderon.CompactTest
end
