module
public import NativeOriginalGradientHalfballMeanSquare
public import NativeBoundaryHalfballVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Explicit geometric constants for the ACTUAL original-gradient boundary
oscillation: inverse-matrix columns are bounded by the real shear norm;
genuine Haar dilation and actual upper-half volume give the EXACT volume
ratio; the physical mean-square estimate therefore has the derived factor
2*L^(dimension+2). No volume/operator/oscillation certificate is assumed.
Attribution: Mathlib Haar scaling/Euclidean norm identities and the credited
PDEAtlas/project actual shear/reflection/variance proofs. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Module SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearMatrix_inverse_column_sq_le
    (v : EuclideanSpace ℝ (Fin m)) (k : Fin (m+1)) :
    (∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2) ≤
      nativeNormalShearRadiusFactor v ^ 2 := by
  have hN : ‖nativeNormalPointShear (-v) (EuclideanSpace.single k (1 : ℝ))‖ ≤
      nativeNormalShearRadiusFactor v := by
    have hb := (nativeNormalPointShear (-v)).toContinuousLinearMap.le_opNorm
      (EuclideanSpace.single k (1 : ℝ))
    change ‖nativeNormalPointShear (-v) (EuclideanSpace.single k (1 : ℝ))‖ ≤
      ‖(nativeNormalPointShear (-v)).toContinuousLinearMap‖ *
        ‖EuclideanSpace.single k (1 : ℝ)‖ at hb
    have hB : ‖nativeNormalPointShear (-v) (EuclideanSpace.single k (1 : ℝ))‖ ≤
        ‖(nativeNormalPointShear (-v)).toContinuousLinearMap‖ := by
      simpa only [PiLp.norm_single,norm_one,mul_one] using hb
    exact hB.trans (by
      rw [nativeNormalPointShear_opNorm_neg]
      exact le_max_left _ _)
  have he : (∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2) =
      ‖nativeNormalPointShear (-v) (EuclideanSpace.single k (1 : ℝ))‖^2 := by
    simpa only [nativeNormalShearMatrix,pow_two] using
      (EuclideanSpace.real_norm_sq_eq
        (nativeNormalPointShear (-v) (EuclideanSpace.single k (1 : ℝ)))).symm
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) hN 2

theorem native_boundary_shear_volume_ratio
    (v z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (joinTangentialNormal (z,0)) r) *
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) (r/nativeNormalShearRadiusFactor v)))⁻¹ =
      2 * nativeNormalShearRadiusFactor v ^ (m+1) := by
  let P := joinTangentialNormal (z,0)
  let L := nativeNormalShearRadiusFactor v
  have hL : 0 < L := nativeNormalShearRadiusFactor_pos v
  have hsmall : 0 < r/L := div_pos hr hL
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hP : P ∈ HalfSpace.boundary (m+1) := by
    change P (PDE.Common.lastIndex (n := m+1)) = 0
    rw [hlast]
    simp [P]
  have hRadius : L * (r/L) = r := by
    field_simp
  have hScale : volume (ball P r) =
      ENNReal.ofReal (L^(m+1)) * volume (ball P (r/L)) := by
    calc
      _ = ENNReal.ofReal (L^(m+1)) *
          volume (ball (0 : EuclideanSpace ℝ (Fin (m+1))) (r/L)) := by
        simpa only [hRadius,finrank_euclideanSpace,Fintype.card_fin] using
          Measure.addHaar_ball_mul_of_pos
            (volume : Measure (EuclideanSpace ℝ (Fin (m+1)))) P hL (r/L)
      _ = _ := by rw [Measure.addHaar_ball_center volume P (r/L)]
  have hScaleReal : volume.real (ball P r) =
      L^(m+1) * volume.real (ball P (r/L)) := by
    have hh := congrArg ENNReal.toReal hScale
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hL.le _)] using hh
  have hVol : 0 < volume.real (ball P (r/L)) :=
    ENNReal.toReal_pos (measure_ball_pos volume P hsmall).ne' measure_ball_lt_top.ne
  change volume.real (ball P r) *
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real (ball P (r/L)))⁻¹ =
      2 * L^(m+1)
  rw [native_boundary_ball_upper_real_volume P hP (r/L),hScaleReal]
  field_simp [hVol.ne']

theorem native_original_gradient_halfball_meanSquare_uniform_geometry
    (v z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) (k : Fin (m+1)) :
    let P := joinTangentialNormal (z,0)
    let s := ball P (r/nativeNormalShearRadiusFactor v)
    let q := wkpCoordinateCLM (singleDerivIndex (m+1) k)
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    let W := nativeOddH10 (nativeNormalShearH10 v U)
    (⨍ x in s, ‖q x - ⨍ y in s,q y
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))‖^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
    2 * nativeNormalShearRadiusFactor v ^ (m+3) *
      ∑ j : Fin (m+1), (⨍ x in ball P r,
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x -
          ⨍ y in ball P r,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2) := by
  let P := joinTangentialNormal (z,0)
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let T := ∑ j : Fin (m+1), (⨍ x in ball P r,
    ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x -
      ⨍ y in ball P r,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2)
  have hT : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro j _
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _)
  have hO := native_original_gradient_halfball_meanSquare_le v z hr U k
  dsimp only at hO ⊢
  rw [native_boundary_shear_volume_ratio v z hr] at hO
  apply hO.trans
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (nativeNormalShearMatrix_inverse_column_sq_le v k)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (pow_nonneg (nativeNormalShearRadiusFactor_pos v).le (m+1)))) hT
  calc
    _ ≤ (2 * nativeNormalShearRadiusFactor v ^ (m+1) *
        nativeNormalShearRadiusFactor v ^ 2) * T := hh
    _ = _ := by
      rw [show m+3 = (m+1)+2 by omega,pow_add]
      ring

end WeightedCalderon.CriticalRegularity
