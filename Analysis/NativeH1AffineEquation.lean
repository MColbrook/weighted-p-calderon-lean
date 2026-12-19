module

public import NativeNormalScaling
public import NativeHalfspaceTestProducts

/-! Genuine compact affine normalization of an all-H1 vector-load equation.
Subtracting an arbitrary native H1 state creates the displayed L2 load
correction. In particular a compact smooth function equal to one on a
window permits subtraction of a level without treating a constant as a
global halfspace H1 element. All equations remain literal native pairings.
Codex AI; reuses native CLMs and Mathlib inner algebra. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem native_matrix_bilinear_sub_first {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (X Z Y : Fin n → DerivLp n 2 Ω) :
    nativeMatrixBilinear A (fun j => X j-Z j) Y =
      nativeMatrixBilinear A X Y-nativeMatrixBilinear A Z Y := by
  classical
  simp only [nativeMatrixBilinear,map_sub,inner_sub_left,Finset.sum_sub_distrib]

def nativeAffineEquationLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (H : WkpSpaceOn n 1 2 Ω) (k t : ℝ) :
    Fin n → DerivLp n 2 Ω :=
  fun i => t • F i + (t*k) •
    ∑ j,multiplicationCoefficientOperator A i j
      (wkpCoordinateCLM (singleDerivIndex n j) H)

theorem native_all_H1_vector_equation_affine {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (U H : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ V : WkpSpaceOn n 1 2 Ω,
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex n j) U)
        (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)=
          -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex n j) V⟫_ℝ))
    (k t : ℝ) :
    ∀ V : WkpSpaceOn n 1 2 Ω,
      nativeMatrixBilinear A
        (fun j => wkpCoordinateCLM (singleDerivIndex n j) (t • (U-k • H)))
        (fun i => wkpCoordinateCLM (singleDerivIndex n i) V)=
          -(∑ j,⟪nativeAffineEquationLoad A F H k t j,
            wkpCoordinateCLM (singleDerivIndex n j) V⟫_ℝ) := by
  classical
  intro V
  simp only [map_smul,map_sub,smul_sub,smul_smul,
    native_matrix_bilinear_sub_first,native_matrix_bilinear_smul_first,hEq V]
  simp only [nativeAffineEquationLoad,inner_add_left,real_inner_smul_left,
    sum_inner,← Finset.mul_sum,nativeMatrixBilinear]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end WeightedCalderon.CriticalRegularity
