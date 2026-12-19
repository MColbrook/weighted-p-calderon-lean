module
public import ActualComplexFiberInnerSupport
/-! The imaginary part of the genuine complex L2 fiber self-pairing vanishes.
The proof compares the actual Lp real/complex inner products by polarization,
then uses integration-by-parts symmetry on both actual test projections.
Codex AI; inherited Mathlib and compact-test attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : TopologicalSpace.Opens (Space 1)}

theorem actualComplexOneDimensionalFourierFiber_self_inner_im
    (h mu : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    (inner ℂ (actualComplexTestToL2
      (actualComplexOneDimensionalFourierFiber h mu k hk v))
      (actualComplexTestToL2 v)).im=0 := by
  let vr := TestFunction.postcompCLM Complex.reCLM v
  let vi := TestFunction.postcompCLM Complex.imCLM v
  have hRe : TestFunction.postcompCLM Complex.reCLM (Complex.I • v) = -vi := by
    ext x
    change (Complex.I * v x).re = -(v x).im
    simp
  have hIm : TestFunction.postcompCLM Complex.imCLM (Complex.I • v) = vr := by
    ext x
    change (Complex.I * v x).im = (v x).re
    simp
  have hCross :
      pairing (actualOneDimensionalFourierFiber h mu k hk vr) vi=
        pairing (actualOneDimensionalFourierFiber h mu k hk vi) vr :=
    (actualOneDimensionalFourierFiber_symmetric h mu k hk vr vi).trans
      (pairing_symm _ _)
  have hNeg : pairing (actualOneDimensionalFourierFiber h mu k hk vr) (-vi)=
      -pairing (actualOneDimensionalFourierFiber h mu k hk vr) vi := by
    change (∫ x,actualOneDimensionalFourierFiber h mu k hk vr x * (-vi x))=_
    simp only [mul_neg,integral_neg]
    rfl
  have hZero :
      inner ℝ (actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h mu k hk v))
        (actualComplexTestToL2 (Complex.I • v))=0 := by
    rw [actualComplexTestToL2_real_inner,
      actualComplexOneDimensionalFourierFiber_re,
      actualComplexOneDimensionalFourierFiber_im,hRe,hIm]
    change pairing (actualOneDimensionalFourierFiber h mu k hk vr) (-vi)+
      pairing (actualOneDimensionalFourierFiber h mu k hk vi) vr=0
    rw [hNeg,hCross]
    ring
  rw [actualComplexTestToL2_smul,actualComplexL2_real_inner_eq_re,
    inner_smul_right] at hZero
  simpa using hZero
end WeightedCalderon.CompactTest
end
