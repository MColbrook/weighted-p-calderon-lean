module
public import NativeShearedOddGradientEnergy
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.Restriction
import Mathlib.Tactic

/-! Genuine boundary-normalized energy of the SAME actual odd/sheared graph
is controlled by ORIGINAL global weak-gradient energy. L2 squares are truly
integrable on the entire ambient space; nonnegative integral restriction and
the checked actual energy bound prove the estimate. No mean-energy or global
L1 inclusion certificate is supplied.
Mathlib L2 norm-square/integral identities and the attributed actual PDEAtlas/
project shear and reflection proofs are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeOddNormalShearH10_mean_gradient_energy_le
    (v : EuclideanSpace ℝ (Fin m))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ) :
    (∑ i : Fin (m+1),⨍ x in ball P r,
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (nativeOddH10 (nativeNormalShearH10 v U)) x‖^2) ≤
    (volume.real (ball P r))⁻¹ * nativeParityL2OperatorBound (m+1)^2 *
      ((m+1 : ℕ) : ℝ)^2 * nativeNormalShearRadiusFactor v ^ 2 *
        ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2 := by
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let q := fun i : Fin (m+1) => wkpCoordinateCLM (singleDerivIndex (m+1) i) W
  have hEach (i : Fin (m+1)) :
      (∫ x in ball P r,‖q i x‖^2) ≤ ‖q i‖^2 := by
    have hInt : Integrable (fun x => ‖q i x‖^2) volume := by
      have hh := (Lp.memLp (q i)).integrable_norm_pow (p := 2) (by norm_num)
      simpa only [domainMeasure,Measure.restrict_univ] using hh
    calc
      _ ≤ ∫ x,‖q i x‖^2 :=
        setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = _ := by
        rw [Lp.norm_sq_eq_integral_norm_sq]
        simp only [domainMeasure,Measure.restrict_univ]
  change (∑ i : Fin (m+1),⨍ x in ball P r,‖q i x‖^2) ≤ _
  calc
    _ = (volume.real (ball P r))⁻¹ *
        ∑ i : Fin (m+1),∫ x in ball P r,‖q i x‖^2 := by
      simp only [setAverage_eq,smul_eq_mul,Finset.mul_sum]
    _ ≤ (volume.real (ball P r))⁻¹ * ∑ i : Fin (m+1),‖q i‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hEach i)
        (inv_nonneg.mpr measureReal_nonneg)
    _ ≤ (volume.real (ball P r))⁻¹ *
        (nativeParityL2OperatorBound (m+1)^2 * ((m+1 : ℕ) : ℝ)^2 *
          nativeNormalShearRadiusFactor v ^ 2 *
            ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2) :=
      mul_le_mul_of_nonneg_left (nativeOddNormalShearH10_gradient_energy_le v U)
        (inv_nonneg.mpr measureReal_nonneg)
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
