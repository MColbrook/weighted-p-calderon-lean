module
public import NativeMetricVectorEnergy
public import NativeLowerPairingBound
public import NativeNegativeTesting

/-! Actual negative-tail tests for a true matrix divergence load A V.
Every component of V is restricted to the literal set u<k as an L2 class.
The original ALL-H10 law, native constant subtraction and genuine positive
composition give the compact test law. Derivative support proves the load
restriction valid for that single test. No lower-tail ALL-test PDE is asserted.
Reuse: attributed native lower-set restriction and PDEAtlas positive cutoff
calculus; new matrix-load assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem exists_actual_metric_negative_cutoff_equation
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (V : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -nativeMatrixBilinear A V (fun i => derivCoordCLM i w))
    (M : ℝ) (hM : 0 ≤ M)
    (hV : ∀ i,∀ᵐ x ∂domainMeasure n Ω,‖V i x‖ ≤ M)
    (k : ℝ) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    ∃ VE : Fin n → DerivLp n 2 Ω,
      (∀ i,(VE i : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => if wkpBaseCoordinateCLM u x < k then V i x else 0) ∧
      (∀ i,‖VE i‖ ≤ M*(domainMeasure n Ω).real
        {x | wkpBaseCoordinateCLM u x < k}^(1/2 : ℝ)) ∧
      let T := nativeLowerTruncation u k
      let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
        ((tsupport_squaredCutoff_subset η).trans hη) T
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
        nativeMatrixBilinear A VE (fun i => derivCoordCLM i v) := by
  choose VE hVE hVEnorm using
    (fun i : Fin n => exists_native_lower_set_L2_restriction u k (V i) M hM (hV i))
  let w := wkpConstant k-u
  let T := nativeLowerTruncation u k
  let v := cutoffH1ToH10 hΩ.isOpen (squaredCutoff η)
    ((tsupport_squaredCutoff_subset η).trans hη) T
  have hC (j : Fin n) :
      wkpCoordinateCLM (singleDerivIndex n j)
        (wkpConstant (n := n) (p := 2) (Ω := Ω) k)=0 :=
    Lp.ext ((wkpConstant_deriv_ae k j).trans
      (Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)).symm)
  have hW : interiorVariableCoeffForm (multiplicationCoefficientOperator A) w v =
      -interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v := by
    have hConst : interiorVariableCoeffForm (multiplicationCoefficientOperator A)
        (wkpConstant (n := n) (p := 2) (Ω := Ω) k) v=0 := by
      simp only [interiorVariableCoeffForm_apply,hC,map_zero,inner_zero_left,
        Finset.sum_const_zero]
    change interiorVariableCoeffForm (multiplicationCoefficientOperator A)
      (wkpConstant k-u) v=_
    rw [map_sub,sub_apply,hConst,zero_sub]
  have hPositive := interiorVariableCoeffForm_posPart_cutoff A w
    (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη)
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) w v =
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v at hPositive
  have hz (i : Fin n) : ∀ᵐ x ∂domainMeasure n Ω,
      ¬wkpBaseCoordinateCLM u x < k → derivCoordCLM i v x=0 := by
    filter_upwards [actual_interior_positive_cutoff_derivative_zero_off
      w (squaredCutoff η) v rfl i,native_constant_sub_base_ae u k] with x hx hwx
    change wkpBaseCoordinateCLM w x=k-wkpBaseCoordinateCLM u x at hwx
    intro hnot
    apply hx
    simpa only [hwx,sub_pos] using hnot
  have hLoad : nativeMatrixBilinear A V (fun i => derivCoordCLM i v) =
      nativeMatrixBilinear A VE (fun i => derivCoordCLM i v) := by
    rw [(native_matrix_bilinear_integral A V _).2,
      (native_matrix_bilinear_integral A VE _).2]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hVE,ae_all_iff.mpr hz] with x hVx hzx
    by_cases hx : wkpBaseCoordinateCLM u x < k
    · simp only [hVx,if_pos hx]
    · simp only [hVx,if_neg hx,hzx _ hx,mul_zero,Finset.sum_const_zero]
  refine ⟨VE,hVE,hVEnorm,?_⟩
  exact hPositive.symm.trans (hW.trans ((congrArg Neg.neg (hEq v)).trans
    ((neg_neg _).trans hLoad)))

end WeightedCalderon.CriticalRegularity
