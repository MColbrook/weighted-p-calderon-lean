module
public import NativeNormalShearEnergyRows
import Mathlib.Tactic

/-! The constructed shear coefficient operators are GENUINE multiplication
by the displayed L-infinity matrix, rather than arbitrary bounded operators.
Linearity in the L-infinity coefficient is proved from Mathlib's actual
heterogeneous Lp scalar-product laws (Apache-2.0). Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualLpMultiplierLinear {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :
    DerivLp n ∞ O →ₗ[ℝ] (DerivLp n 2 O →L[ℝ] DerivLp n 2 O) where
  toFun := mulLpLeft
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro u
    exact Lp.smul_add a b u
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro u
    exact Lp.smul_assoc c a u

variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearCoefficients
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1))) :
    Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) :=
  fun i j => ∑ k : Fin (m+1), ∑ l : Fin (m+1),
    (nativeNormalShearMatrix (-v) i k*nativeNormalShearMatrix (-v) j l) •
      nativeNormalShearLp v (a k l)

theorem nativeNormalShearCoefficients_operator
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1))) :
    multiplicationCoefficientOperator (nativeNormalShearCoefficients v a) =
      nativeNormalShearCoefficientOperator v a := by
  funext i j
  change actualLpMultiplierLinear (HalfSpace.upper (m+1))
      (∑ k : Fin (m+1), ∑ l : Fin (m+1),
        (nativeNormalShearMatrix (-v) i k*nativeNormalShearMatrix (-v) j l) •
          nativeNormalShearLp v (a k l)) = _
  simp only [map_sum,map_smul]
  rfl

end WeightedCalderon.CriticalRegularity
