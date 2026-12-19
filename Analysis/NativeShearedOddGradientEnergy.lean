module
public import NativePhysicalHalfballOscillationBound
public import NativeParityLpProduct
import Mathlib.Tactic

/-! The SAME actual odd/sheared weak graph has global gradient energy
bounded by ORIGINAL gradient energy. Actual L2 pullback isometry, literal finite
weak rows, genuine reflection CLM norms and finite Cauchy supply the constants.
The fixed reflection operator bound depends only on dimension, BEFORE every
shear/state; no energy, regularity or inverse-gradient certificate is supplied.
Attribution: pinned Mathlib operator/Lp/Cauchy and PDEAtlas actual graph/
reflection, with credited project shear proofs. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeParityL2OperatorBound (n : ℕ) [Fact (0 < n)] : ℝ :=
  ‖nativeParityExtend (n := n) (p := 2) true‖ +
    ‖nativeParityExtend (n := n) (p := 2) false‖ + 1

theorem nativeParityL2OperatorBound_pos (n : ℕ) [Fact (0 < n)] :
    0 < nativeParityL2OperatorBound n := by
  unfold nativeParityL2OperatorBound
  positivity

theorem nativeParityExtend_L2_norm_le
    {n : ℕ} [Fact (0 < n)] (b : Bool) (u : DerivLp n 2 (HalfSpace.upper n)) :
    ‖nativeParityExtend b u‖ ≤ nativeParityL2OperatorBound n * ‖u‖ := by
  have hB : ‖nativeParityExtend (n := n) (p := 2) b‖ ≤ nativeParityL2OperatorBound n := by
    cases b <;> dsimp only [nativeParityL2OperatorBound] <;>
      linarith [norm_nonneg (nativeParityExtend (n := n) (p := 2) true),
        norm_nonneg (nativeParityExtend (n := n) (p := 2) false)]
  exact ((nativeParityExtend b).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg u))

variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearMatrix_entry_norm_le_radius
    (v : EuclideanSpace ℝ (Fin m)) (i j : Fin (m+1)) :
    ‖nativeNormalShearMatrix v i j‖ ≤ nativeNormalShearRadiusFactor v := by
  have hCoord : ‖nativeNormalShearMatrix v i j‖ ≤
      ‖nativeNormalPointShear v (EuclideanSpace.single j (1 : ℝ))‖ :=
    PiLp.norm_apply_le _ _
  have hb := (nativeNormalPointShear v).toContinuousLinearMap.le_opNorm
    (EuclideanSpace.single j (1 : ℝ))
  change ‖nativeNormalPointShear v (EuclideanSpace.single j (1 : ℝ))‖ ≤
    ‖(nativeNormalPointShear v).toContinuousLinearMap‖ *
      ‖EuclideanSpace.single j (1 : ℝ)‖ at hb
  have hB : ‖nativeNormalPointShear v (EuclideanSpace.single j (1 : ℝ))‖ ≤
      ‖(nativeNormalPointShear v).toContinuousLinearMap‖ := by
    simpa only [PiLp.norm_single,norm_one,mul_one] using hb
  exact hCoord.trans (hB.trans (le_max_left _ _))

theorem nativeNormalShearH1_gradient_energy_le
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (nativeNormalShearH1 v U)‖^2) ≤
      ((m+1 : ℕ) : ℝ)^2 * nativeNormalShearRadiusFactor v ^ 2 *
        ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i) U‖^2 := by
  let S := ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i) U‖
  let E := ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i) U‖^2
  let L := nativeNormalShearRadiusFactor v
  have hCS : S^2 ≤ ((m+1 : ℕ) : ℝ) * E := by
    simpa [S,E] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin (m+1) => (1 : ℝ))
      (fun i : Fin (m+1) => ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) U‖)
  have hRow (i : Fin (m+1)) :
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v U)‖ ≤ L*S := by
    rw [nativeNormalShearH1_derivative]
    simp only [nativeNormalShearDerivativeRow,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply]
    change ‖∑ j : Fin (m+1),nativeNormalShearMatrix v j i •
      nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)‖ ≤ L*S
    calc
      _ ≤ ∑ j : Fin (m+1),‖nativeNormalShearMatrix v j i •
          nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin (m+1),‖nativeNormalShearMatrix v j i‖ *
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul,(nativeNormalShearLp v).norm_map]
      _ ≤ ∑ j : Fin (m+1),L * ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right
          (nativeNormalShearMatrix_entry_norm_le_radius v j i) (norm_nonneg _)
      _ = L*S := (Finset.mul_sum _ _ _).symm
  have hSq (i : Fin (m+1)) :
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v U)‖^2 ≤
        ((m+1 : ℕ) : ℝ)*L^2*E := by
    calc
      _ ≤ (L*S)^2 := pow_le_pow_left₀ (norm_nonneg _) (hRow i) 2
      _ = L^2*S^2 := mul_pow _ _ _
      _ ≤ L^2*(((m+1 : ℕ) : ℝ)*E) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _ : Fin (m+1),((m+1 : ℕ) : ℝ)*L^2*E :=
      Finset.sum_le_sum fun i _ => hSq i
    _ = ((m+1 : ℕ) : ℝ)*(((m+1 : ℕ) : ℝ)*L^2*E) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = _ := by ring

theorem nativeOddNormalShearH10_gradient_energy_le
    (v : EuclideanSpace ℝ (Fin m))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) :
    (∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (nativeOddH10 (nativeNormalShearH10 v U))‖^2) ≤
      nativeParityL2OperatorBound (m+1) ^ 2 *
        ((m+1 : ℕ) : ℝ)^2 * nativeNormalShearRadiusFactor v ^ 2 *
          ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2 := by
  let V := nativeNormalShearH10 v U
  have hCoord (i : Fin (m+1)) :
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeOddH10 V)‖ ≤
        nativeParityL2OperatorBound (m+1) *
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (nativeNormalShearH1 v U)‖ := by
    have hc : wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeOddH10 V) =
        nativeParityExtend (decide (i = PDE.Common.lastIndex (n := m+1)))
          (wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) := by
      rw [nativeOddH10_coordinate]
      by_cases hi : i = PDE.Common.lastIndex (n := m+1) <;> simp [nativeParityExtend,hi]
    rw [hc]
    have hh := nativeParityExtend_L2_norm_le
      (decide (i = PDE.Common.lastIndex (n := m+1)))
      (wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))))
    simpa only [V,nativeNormalShearH10_coe] using hh
  have hSq (i : Fin (m+1)) :
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeOddH10 V)‖^2 ≤
        nativeParityL2OperatorBound (m+1)^2 *
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (nativeNormalShearH1 v U)‖^2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (hCoord i) 2).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ ∑ i : Fin (m+1),nativeParityL2OperatorBound (m+1)^2 *
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (nativeNormalShearH1 v U)‖^2 := Finset.sum_le_sum fun i _ => hSq i
    _ = nativeParityL2OperatorBound (m+1)^2 *
        ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (nativeNormalShearH1 v U)‖^2 := (Finset.mul_sum _ _ _).symm
    _ ≤ nativeParityL2OperatorBound (m+1)^2 *
        (((m+1 : ℕ) : ℝ)^2 * nativeNormalShearRadiusFactor v ^ 2 *
          ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2) :=
      mul_le_mul_of_nonneg_left (nativeNormalShearH1_gradient_energy_le v U) (sq_nonneg _)
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
