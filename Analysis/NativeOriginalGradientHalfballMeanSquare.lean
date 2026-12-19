module
public import NativeOriginalGradientHalfballIntegral
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Quadratic
import Mathlib.Tactic

/-! TRUE physical half-ball mean-square oscillation of the ORIGINAL weak
gradient follows from the SAME actual reflected/sheared full-ball oscillations.
The genuine average-minimizing theorem is reused; the exact physical/full
volume ratio is retained explicitly, rather than assumed bounded. Every
gradient, average and inverse matrix is the actual constructed one.
Attribution: PDEAtlas Team's quadratic Campanato proof and Mathlib variance/
averages, with the credited actual shear and integral transport. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem native_original_gradient_halfball_meanSquare_le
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
    volume.real (ball P r) *
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real s)⁻¹ *
      (∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2) *
        ∑ j : Fin (m+1), (⨍ x in ball P r,
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) W x -
            ⨍ y in ball P r,wkpCoordinateCLM (singleDerivIndex (m+1) j) W y‖^2) := by
  let P := joinTangentialNormal (z,0)
  let s := ball P (r/nativeNormalShearRadiusFactor v)
  let q := wkpCoordinateCLM (singleDerivIndex (m+1) k)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let qnew := fun j : Fin (m+1) => wkpCoordinateCLM (singleDerivIndex (m+1) j) W
  let c := fun j : Fin (m+1) => ⨍ y in ball P r,qnew j y
  let cPhys := ∑ j : Fin (m+1),c j * nativeNormalShearMatrix (-v) j k
  let C := ∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2
  have hqMem : MemLp (fun x => q x) 2
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict s) :=
    (Lp.memLp q).mono_measure Measure.restrict_le_self
  have hVar := PDE.Elliptic.Regularity.Campanato.setAverage_norm_sub_average_sq_le
    hqMem cPhys
  have hInt := native_original_gradient_halfball_integral_error v z hr U k c
  have hSum :
      (∑ j : Fin (m+1),∫ y in ball P r,‖qnew j y-c j‖^2) =
      volume.real (ball P r) *
        ∑ j : Fin (m+1),(⨍ y in ball P r,‖qnew j y-c j‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hh := measure_smul_setAverage (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m+1)))))
      (fun y => ‖qnew j y-c j‖^2) (s := ball P r) measure_ball_lt_top.ne
    simpa only [smul_eq_mul] using hh.symm
  change (⨍ x in s,‖q x-⨍ y in s,q y
      ∂domainMeasure (m+1) (HalfSpace.upper (m+1))‖^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
    volume.real (ball P r) *
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real s)⁻¹ *
      C * ∑ j : Fin (m+1),(⨍ y in ball P r,‖qnew j y-c j‖^2)
  calc
    _ ≤ (⨍ x in s,‖q x-cPhys‖^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) := hVar
    _ = ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real s)⁻¹ *
        (∫ x in s,‖q x-cPhys‖^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) := by
      rw [setAverage_eq,smul_eq_mul]
    _ ≤ ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real s)⁻¹ *
        (C * ∑ j : Fin (m+1),∫ y in ball P r,‖qnew j y-c j‖^2) :=
      mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr measureReal_nonneg)
    _ = _ := by
      rw [hSum]
      ring

end WeightedCalderon.CriticalRegularity
