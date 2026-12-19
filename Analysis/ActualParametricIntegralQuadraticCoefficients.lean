module
public import ActualIntegralQuadraticCoordinateCoefficients
public import CompactParametricSmoothIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Genuine joint smoothness of the literal integral Taylor coefficients.
Both state derivatives are the actual Frechet derivatives of the original
parameter-dependent map. Compact parameter integration derives smoothness;
no derivative-of-integral conclusion is supplied. Codex AI, reusing
Native's attributed compact parameter integral and Mathlib calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_integral_quadratic_coordinate_coefficient_contDiff
    (J : P→E→F) (hJ : ContDiff ℝ ∞ (Function.uncurry J))
    (Z0 : P→E) (hZ0 : ContDiff ℝ ∞ Z0) (i j : Fin n) :
    ContDiff ℝ ∞ (fun q : P×E =>
      actualIntegralQuadraticCoordinateCoefficient (J q.1) (Z0 q.1) q.2 i j) := by
  have hLift : ContDiff ℝ ∞ (fun q : (P×E)×E => J q.1.1 q.2) :=
    hJ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hFirst : ContDiff ℝ ∞ (fun q : P×E => fderiv ℝ (J q.1) q.2) :=
    ContDiff.fderiv (f := fun q : P×E => J q.1) (g := fun q => q.2)
      hLift contDiff_snd (by simp)
  have hLiftFirst : ContDiff ℝ ∞
      (fun q : (P×E)×E => fderiv ℝ (J q.1.1) q.2) :=
    hFirst.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hSecond : ContDiff ℝ ∞
      (fun q : P×E => fderiv ℝ (fderiv ℝ (J q.1)) q.2) :=
    ContDiff.fderiv (f := fun q : P×E => fderiv ℝ (J q.1))
      (g := fun q => q.2) hLiftFirst contDiff_snd (by simp)
  let A (q : P×E) (t : ℝ) : F :=
    (1-t) • fderiv ℝ (fderiv ℝ (J q.1)) (Z0 q.1+t • q.2)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  have hPath : ContDiff ℝ ∞
      (fun q : (P×E)×ℝ => (q.1.1,Z0 q.1.1+q.2 • q.1.2)) :=
    contDiff_fst.fst.prodMk ((hZ0.comp contDiff_fst.fst).add
      (contDiff_snd.smul contDiff_fst.snd))
  have hA : ContDiff ℝ ∞ (Function.uncurry A) :=
    (contDiff_const.sub contDiff_snd).smul
      (((hSecond.comp hPath).clm_apply contDiff_const).clm_apply contDiff_const)
  have hIntegral := CompactParameterIntegral.contDiff_compact_parametric_integral
    A hA (Icc (0:ℝ) 1) isCompact_Icc
  simpa only [actualIntegralQuadraticCoordinateCoefficient,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Icc_eq_integral_Ioc,A] using! hIntegral

end WeightedCalderon
end
