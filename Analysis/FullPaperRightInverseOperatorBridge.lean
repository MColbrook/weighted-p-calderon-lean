module
public import production_contract_full.RightInverseVocabulary
public import FullPaperFiniteApproximation
public import FullPaperSobolevSourceBridge
public import ActualConjugatedFullCoefficientRightInverse
/-! Exact original-coordinate formulas for the full right inverse. The native
corrected-coordinate/flux constructions and Banach inverse proof are reused with
their attribution. Concrete Mathlib statement bridge: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem flattenKappa_eq_native (p : ℝ) :
    flattenKappa p=WeightedCalderon.Profile.kappa p := rfl
theorem flattenPhase_eq_native (p : ℝ) (hp : 1<p) :
    flattenPhase p=WeightedCalderon.Profile.flattenPhase p hp := by
  funext s
  simp only [flattenPhase,WeightedCalderon.Profile.flattenPhase,
    inverseProfilePhase_eq_native p hp,flattenKappa_eq_native]
theorem flattenInverse_eq_native (p : ℝ) :
    flattenInverse p=WeightedCalderon.Profile.flattenInverse p := rfl
theorem baseFlatten_eq_native {n : ℕ} (p : ℝ) (hp : 1<p) (h : ℝ) :
    baseFlatten (n:=n) p h=WeightedCalderon.Profile.euclideanFlatten n p hp h := by
  funext x
  simp only [baseFlatten,profileRadius_eq_native p hp,flattenPhase_eq_native p hp]
  rfl
theorem correctedSlowMap_eq_native {n : ℕ} (h : ℝ)
    (ell theta : Space (n+2) × ℝ → ℝ) :
    correctedSlowMap h ell theta=
      WeightedCalderon.Profile.correctedSlowMap h 0 1 ell theta := by
  funext x
  simp only [correctedSlowMap,WeightedCalderon.Profile.correctedSlowMap,
    WeightedCalderon.Profile.slowCoordinatePerturbation,
    WeightedCalderon.Profile.slowCorrectionFamily,EuclideanSpace.basisFun_apply]
theorem correctedFlatten_eq_native {n : ℕ} (p : ℝ) (hp : 1<p) (h : ℝ)
    (ell theta : Space (n+2) × ℝ → ℝ) :
    correctedFlatten p h ell theta=
      WeightedCalderon.Profile.correctedFlatten n p hp h ell theta := by
  funext x
  simp only [correctedFlatten,WeightedCalderon.Profile.correctedFlatten,
    baseFlatten_eq_native p hp,correctedSlowMap_eq_native]
theorem correctedFlattenInverse_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2) × ℝ → ℝ)
    (C : WeightedCalderon.Profile.SlowCoordinateControl 0 1 ell theta)
    (h : ℝ) (hh : h≠0) (hs : |h|<C.radius) :
    correctedFlattenInverse p h ell theta=
      WeightedCalderon.Profile.correctedFlattenInverse n p hp ell theta C h hh hs := by
  funext y
  unfold correctedFlattenInverse
  rw [correctedFlatten_eq_native p hp]
  let E := WeightedCalderon.Profile.correctedFlattenHomeomorph n p hp ell theta C h hh hs
  apply E.injective
  exact (Function.rightInverse_invFun E.surjective y).trans (E.apply_symm_apply y).symm
theorem relativeAmplitude_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (C : WeightedCalderon.Profile.SlowCoordinateControl 0 1
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M))
    (h : ℝ) (hh : h≠0) (hs : |h|<C.radius) :
    relativeAmplitude p d M h=WeightedCalderon.Profile.actualRelativeAmplitude n p hp
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C d.corrector M h hh hs := by
  funext y
  simp only [relativeAmplitude,WeightedCalderon.Profile.actualRelativeAmplitude,
    correctedFlattenInverse_eq_native p hp _ _ C h hh hs,
    flattenInverse_eq_native,finiteProfileFamily_eq_native p hp,profileRadius_eq_native p hp]
theorem relativeGradient_eq_native {n : ℕ} (h : ℝ) (f : Space (n+2) → ℝ) :
    relativeGradient h f=WeightedCalderon.Profile.relativeGradient 0 h f := by
  funext x
  simp only [relativeGradient,WeightedCalderon.Profile.relativeGradient,
    EuclideanSpace.basisFun_apply]
theorem transformedFlux_eq_native {n : ℕ} (p gamma detJ : ℝ)
    (J : Space n →L[ℝ] Space n) :
    transformedFlux p gamma detJ J=
      WeightedCalderon.Profile.transformedFlux p gamma detJ J := by
  funext Z
  simp only [transformedFlux,WeightedCalderon.Profile.transformedFlux,
    WeightedCalderon.flux,one_mul]
theorem linearizedDerivative_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (C : WeightedCalderon.Profile.SlowCoordinateControl 0 1
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M))
    (c : Space (n+2) → ℝ) (h : ℝ) (hh : h≠0) (hs : |h|<C.radius) :
    linearizedDerivative p d M c h=
      WeightedCalderon.Profile.actualTransformedDerivativeEntries p hp
        (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C
        d.corrector M c h hh hs := by
  funext i j y
  simp only [linearizedDerivative,WeightedCalderon.Profile.actualTransformedDerivativeEntries,
    correctedFlattenInverse_eq_native p hp _ _ C h hh hs,
    correctedFlatten_eq_native p hp,relativeAmplitude_eq_native p hp d M C h hh hs,
    relativeGradient_eq_native,transformedFlux_eq_native,EuclideanSpace.basisFun_apply]
theorem shiftedLinearizedRow_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (C : WeightedCalderon.Profile.SlowCoordinateControl 0 1
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M))
    (c : Space (n+2) → ℝ) (h : ℝ) (hh : h≠0) (hs : |h|<C.radius)
    (f : Space (n+2) → ℝ) (i : Fin (n+2)) :
    shiftedLinearizedRow p d M c h f i=
      WeightedCalderon.CompactTest.shiftedScalarRow h 0
        (WeightedCalderon.Profile.actualTransformedDerivativeEntries p hp
          (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C
          d.corrector M c h hh hs) f i := by
  funext y
  simp only [shiftedLinearizedRow,WeightedCalderon.CompactTest.shiftedScalarRow,
    linearizedDerivative_eq_native p hp d M C c h hh hs,coordinatePartial_eq_native]
theorem transformedLinearizedOperator_eq_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (M : ℕ)
    (C : WeightedCalderon.Profile.SlowCoordinateControl 0 1
      (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M))
    (c : Space (n+2) → ℝ) (h : ℝ) (hh : h≠0) (hs : |h|<C.radius) :
    transformedLinearizedOperator p d M c h=
      WeightedCalderon.Profile.actualTransformedLinearizedScalar p hp
        (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) C
        d.corrector M c h hh hs := by
  funext f y
  simp only [transformedLinearizedOperator,
    WeightedCalderon.Profile.actualTransformedLinearizedScalar,
    WeightedCalderon.CompactTest.normalizedSourceScalarOperator,
    WeightedCalderon.CompactTest.modelLeftDrift,
    correctedFlattenInverse_eq_native p hp _ _ C h hh hs,
    flattenKappa_eq_native,shiftedLinearizedRow_eq_native p hp d M C c h hh hs,
    coordinatePartial_eq_native]

end PalomarPaper
