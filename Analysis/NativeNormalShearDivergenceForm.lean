module
public import NativeNormalShearCoefficients
public import NativeNormalShearH10
import Mathlib.Tactic

/-! Genuine ALL-H10 divergence-form transport by the constructed normal shear.
The energy congruence and forcing transformation are proved from the actual
weak gradients and true volume preservation. The final coefficients are real
L-infinity multiplication fields. No transformed PDE certificate is supplied.
Mathlib finite sums and PDEAtlas actual forms reused (Apache-2.0); Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem native_normal_shear_energy_pairing
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (∑ i : Fin (m+1), ∑ j : Fin (m+1),
      ⟪nativeNormalShearCoefficientOperator v a i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)),
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ) =
    ∑ k : Fin (m+1), ∑ l : Fin (m+1),
      ⟪multiplicationCoefficientOperator a k l
          (wkpCoordinateCLM (singleDerivIndex (m+1) l) U),
        wkpCoordinateCLM (singleDerivIndex (m+1) k) V⟫_ℝ := by
  let f (i j k l : Fin (m+1)) : ℝ :=
    (nativeNormalShearMatrix (-v) i k*nativeNormalShearMatrix (-v) j l) *
      ⟪nativeNormalShearLp v (a k l) •
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U),
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ
  have hNew :
      (∑ i : Fin (m+1), ∑ j : Fin (m+1),
        ⟪nativeNormalShearCoefficientOperator v a i j
            (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)),
          wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ) =
      ∑ i : Fin (m+1), ∑ j : Fin (m+1), ∑ k : Fin (m+1), ∑ l : Fin (m+1), f i j k l := by
    simp only [nativeNormalShearCoefficientOperator,sum_apply,smul_apply,
      sum_inner,real_inner_smul_left,mulLpLeft_apply,f]
  have hOld :
      (∑ k : Fin (m+1), ∑ l : Fin (m+1),
        ⟪multiplicationCoefficientOperator a k l
            (wkpCoordinateCLM (singleDerivIndex (m+1) l) U),
          wkpCoordinateCLM (singleDerivIndex (m+1) k) V⟫_ℝ) =
      ∑ k : Fin (m+1), ∑ l : Fin (m+1), ∑ i : Fin (m+1), ∑ j : Fin (m+1), f i j k l := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simpa only [multiplicationCoefficientOperator_apply,f] using
      native_normal_shear_energy_pair_row v (a k l) U V k l
  have hSwap :
      (∑ i : Fin (m+1), ∑ j : Fin (m+1), ∑ k : Fin (m+1), ∑ l : Fin (m+1), f i j k l) =
      ∑ k : Fin (m+1), ∑ l : Fin (m+1), ∑ i : Fin (m+1), ∑ j : Fin (m+1), f i j k l := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm
        (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1))))
        (t := (Finset.univ : Finset (Fin (m+1) × Fin (m+1))))
        (f := fun p q => f p.1 p.2 q.1 q.2))
  exact hNew.trans (hSwap.trans hOld.symm)

theorem actual_normal_shear_divergence_equation
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hU : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      variableCoeffForm (multiplicationCoefficientOperator (nativeNormalShearCoefficients v a))
        (nativeNormalShearH10 v U) V =
          ∑ i, ⟪nativeNormalShearForcing v F i,derivCoordCLM i V⟫_ℝ := by
  intro V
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
  have ho := hU Vo
  change (∑ k : Fin (m+1), ∑ l : Fin (m+1),
      ⟪multiplicationCoefficientOperator a k l
          (wkpCoordinateCLM (singleDerivIndex (m+1) l) (U : WkpSpaceOn (m+1) 1 2 _)),
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (Vo : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ) =
    ∑ i : Fin (m+1), ⟪F i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) (Vo : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ at ho
  rw [nativeNormalShearCoefficients_operator,variableCoeffForm_apply]
  change (∑ i : Fin (m+1), ∑ j : Fin (m+1),
      ⟪nativeNormalShearCoefficientOperator v a i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)),
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (V : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ) =
    ∑ i : Fin (m+1), ⟪nativeNormalShearForcing v F i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) (V : WkpSpaceOn (m+1) 1 2 _)⟫_ℝ
  exact he.trans (ho.trans hf.symm)

end WeightedCalderon.CriticalRegularity
