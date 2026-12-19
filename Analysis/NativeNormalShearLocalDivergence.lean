module
public import NativeNormalShearRadialGeometry
public import NativeNormalShearDivergenceForm
import Mathlib.Tactic

/-! The actual normal shear transports a LOCAL all-H10-test equation.
Inverse-test support on the smaller ball is proved by genuine AE composition,
the actual inverse shear and the derived half-ball map. No global equation is
inferred from a cutoff core, and no test-support transport is assumed.
Reuses attributed Mathlib measure-preserving composition and pinned PDEAtlas
Sobolev graph/form proofs through the checked native shear. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearH10_inverse_support_ball
    (v z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hV : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∉ ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v) →
        wkpBaseCoordinateCLM
          (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y = 0) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ ball (joinTangentialNormal (z,0)) R →
        wkpBaseCoordinateCLM
          (nativeNormalShearH10 (-v) V :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0 := by
  have hPull := (nativeNormalPointShear_measurePreserving_upper (-v)).quasiMeasurePreserving.ae hV
  have hBase := nativeNormalShearH1_base_ae (-v)
    (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  filter_upwards [hPull,hBase,ae_restrict_mem (HalfSpace.measurableSet_upper (m+1))]
    with x hpx hbx hxUpper
  intro hxOut
  change wkpBaseCoordinateCLM
    (nativeNormalShearH1 (-v)
      (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) x = 0
  rw [hbx]
  apply hpx
  intro hy
  have hxHeight : 0 < x (Fin.last m) := by
    simpa only [HalfSpace.upper,mem_ofPred_eq,hlast] using hxUpper
  have hyHeight : 0 ≤ nativeNormalPointShear (-v) x (Fin.last m) := by
    rw [nativeNormalPointShear_height]
    exact hxHeight.le
  have hMap := nativeNormalPointShear_maps_closed_halfball v z hR
    (nativeNormalPointShear (-v) x) ⟨hyHeight,hy⟩
  have hBack : x ∈ ball (joinTangentialNormal (z,0)) R := by
    simpa only [nativeNormalPointShear_apply_neg_apply] using hMap.2
  exact hxOut hBack

theorem actual_normal_shear_local_divergence_equation
    (v z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hU : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∉ ball (joinTangentialNormal (z,0)) R →
          wkpBaseCoordinateCLM
            (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∉ ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v) →
          wkpBaseCoordinateCLM
            (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y = 0) →
      variableCoeffForm (multiplicationCoefficientOperator (nativeNormalShearCoefficients v a))
        (nativeNormalShearH10 v U) V =
          ∑ i, ⟪nativeNormalShearForcing v F i,derivCoordCLM i V⟫_ℝ := by
  intro V hV
  let Vo := nativeNormalShearH10 (-v) V
  have hTest : nativeNormalShearH1 v
      (Vo : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) =
      (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :=
    nativeNormalShearH1_neg_right v V
  have he := native_normal_shear_energy_pairing v a
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (Vo : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  rw [hTest] at he
  have hf := native_normal_shear_forcing_pairing v F
    (Vo : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  rw [hTest] at hf
  have ho := hU Vo (nativeNormalShearH10_inverse_support_ball v z hR V hV)
  change (∑ k : Fin (m+1), ∑ l : Fin (m+1),
      ⟪multiplicationCoefficientOperator a k l
          (wkpCoordinateCLM (singleDerivIndex (m+1) l)
            (U : WkpSpaceOn (m+1) 1 2 _)),
        wkpCoordinateCLM (singleDerivIndex (m+1) k)
          (Vo : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ) =
    ∑ i : Fin (m+1), ⟪F i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (Vo : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ at ho
  rw [nativeNormalShearCoefficients_operator,variableCoeffForm_apply]
  change (∑ i : Fin (m+1), ∑ j : Fin (m+1),
      ⟪nativeNormalShearCoefficientOperator v a i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)),
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (V : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ) =
    ∑ i : Fin (m+1), ⟪nativeNormalShearForcing v F i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (V : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ
  exact he.trans (ho.trans hf.symm)

end WeightedCalderon.CriticalRegularity
