module
public import NativeNormalShearAlgebra
import Mathlib.Tactic

/-! The actual inverse-gradient identity of the constructed weak shear
pullback. It follows from equality of the real H1 graphs, the proved weak
coordinate rows and the genuine inverse Lp pullback. No inverse-gradient
or matrix relation is assumed. Codex AI; Mathlib/PDEAtlas Apache-2.0
linear/weak-coordinate proofs reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearMatrix (v : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => nativeNormalPointShear v (EuclideanSpace.single j 1) i

theorem nativeNormalShearH1_gradient_inverse
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : Fin (m+1)) :
    nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) k) U) =
      ∑ j : Fin (m+1), nativeNormalShearMatrix (-v) j k •
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U) := by
  have hInv := nativeNormalShearH1_derivative (-v) (nativeNormalShearH1 v U) k
  rw [nativeNormalShearH1_neg_left] at hInv
  simp only [nativeNormalShearDerivativeRow,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply] at hInv
  change wkpCoordinateCLM (singleDerivIndex (m+1) k) U =
    ∑ j : Fin (m+1), nativeNormalShearMatrix (-v) j k •
      nativeNormalShearLp (-v)
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)) at hInv
  have h := congrArg (fun w : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) =>
    nativeNormalShearLp v w) hInv
  simpa only [map_sum,map_smul,nativeNormalShearLp_neg_right,nativeNormalShearMatrix] using h

end WeightedCalderon.CriticalRegularity
