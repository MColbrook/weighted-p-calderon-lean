module
public import NativeShearedOriginalGradientRepresentatives
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The actual original weak-gradient error is controlled by the SAME actual
odd/sheared gradient errors and the literal inverse-matrix column. Finite
Cauchy-Schwarz gives the genuine squared bound for EVERY centre vector;
no oscillation or gradient identification certificate is supplied.
Attribution: Mathlib finite Cauchy-Schwarz and the credited checked actual
PDEAtlas/project weak coordinate and inverse-shear identities.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearH10_original_gradient_error_ae
    (v : EuclideanSpace ℝ (Fin m))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (k : Fin (m+1)) (c : Fin (m+1) → ℝ) :
    ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
            (nativeNormalPointShear v y) -
        ∑ j : Fin (m+1),c j * nativeNormalShearMatrix (-v) j k‖^2 ≤
      (∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2) *
        ∑ j : Fin (m+1),
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (nativeOddH10 (nativeNormalShearH10 v U)) y - c j‖^2 := by
  filter_upwards [nativeNormalShearH10_original_gradient_ae v U k] with y hy
  have he :
      wkpCoordinateCLM (singleDerivIndex (m+1) k)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
            (nativeNormalPointShear v y) -
        ∑ j : Fin (m+1),c j * nativeNormalShearMatrix (-v) j k =
      ∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k *
        (wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (nativeOddH10 (nativeNormalShearH10 v U)) y - c j) := by
    rw [hy,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,Real.norm_eq_abs,sq_abs]
  simpa only [Real.norm_eq_abs,sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin (m+1) => nativeNormalShearMatrix (-v) j k)
      (fun j : Fin (m+1) => wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (nativeOddH10 (nativeNormalShearH10 v U)) y - c j)

end WeightedCalderon.CriticalRegularity
