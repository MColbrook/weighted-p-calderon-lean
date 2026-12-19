module
public import InteriorPositiveVectorCaccioppoli
public import NativeEquationScaling

/-! True affine normalization and open-domain restriction of an actual
ALL-H10 vector divergence equation. Constant subtraction has zero genuine weak
rows, and zero extension of actual H10 tests gives the restricted equation.
No normalized or local PDE is supplied. Codex AI; attributed pinned PDEAtlas
DivergenceForm.restrict and NativeEquationScaling bilinear proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_vector_divergence_affine_normalization
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ))
    (t k : ℝ) :
    ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A)
        (t • (u-wkpConstant k)) v =
          -(∑ j,⟪t • F j,derivCoordCLM j v⟫_ℝ) := by
  have hD (j : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n j) (u-wkpConstant k)=
        wkpCoordinateCLM (singleDerivIndex n j) u := by
    have hc : wkpCoordinateCLM (singleDerivIndex n j)
        (wkpConstant (n := n) (p := 2) (Ω := Ω) k)=0 :=
      Lp.ext ((wkpConstant_deriv_ae k j).trans
        (Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)).symm)
    simp only [map_sub,hc,sub_zero]
  intro v
  rw [map_smul,smul_apply]
  have hForm : interiorVariableCoeffForm (multiplicationCoefficientOperator A)
      (u-wkpConstant k) v =
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v := by
    simp only [interiorVariableCoeffForm_apply,hD]
  rw [hForm,hEq v]
  simp only [real_inner_smul_left,smul_eq_mul,←Finset.mul_sum]
  ring

theorem actual_vector_divergence_equation_restrict
    {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hsub : V ⊆ Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) :
    ∀ v : H10SpaceOn n V,
      interiorVariableCoeffForm (multiplicationCoefficientOperator
        (fun i j => restrictDerivLp hsub (A i j)))
          (restrictCLM hV.measurableSet hsub u) v =
            -(∑ j,⟪restrictDerivLp hsub (F j),derivCoordCLM j v⟫_ℝ) := by
  intro v
  rw [interiorVariableCoeffForm_restrict hV hΩ hsub A u v,hEq]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    ZeroTrace.inner_zeroExtendH10ToSuperset_coordinate_eq_inner_restrict
      hV hΩ hsub (F j) v (singleDerivIndex n j)

end WeightedCalderon.CriticalRegularity
