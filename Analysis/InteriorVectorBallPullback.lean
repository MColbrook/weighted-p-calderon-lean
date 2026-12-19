module
public import InteriorVectorEquationTransport
public import NativeBallPullback
public import NativeDivergenceFreeFluxDifferentiation

/-! True affine ball pullback of ALL-H10 VECTOR divergence laws.
The actual load scales by a, while the actual H1 gradient and smooth test
derivative supply the second factor a. Every native row, Jacobian and density
step is proved; no scaled PDE certificate. Codex AI; attributed direct
adaptation of pinned PDEAtlas Rescaling.Forcing (Apache2) and Mathlib Lp. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling PDE PDE.Analysis
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_vector_divergence_equation_of_compact_tests
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (h : ∀ φ : TestFunctionOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u (testFunctionToH10 φ) =
        -(∑ i,⟪F i,derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ)) :
    ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -(∑ i,⟪F i,derivCoordCLM i w⟫_ℝ) := by
  let rhs := fun w : H10SpaceOn n Ω => -(∑ i,⟪F i,derivCoordCLM i w⟫_ℝ)
  have hCont : Continuous rhs := by
    apply Continuous.neg
    apply continuous_finset_sum
    intro i _
    exact continuous_const.inner (derivCoordCLM i).continuous
  have hEq : (fun w : H10SpaceOn n Ω =>
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w) ∘
        testFunctionToH10Linear = rhs ∘ testFunctionToH10Linear := by
    funext φ
    exact h φ
  exact fun w => congrFun (denseRange_testFunctionToH10Linear.equalizer
    (interiorVariableCoeffForm (multiplicationCoefficientOperator A) u).continuous hCont hEq) w

theorem actual_vector_divergence_equation_scaled_ball
    {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (F : Fin n → DerivLp n 2 (ball z (a*r)))
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (hEq : ∀ w : H10SpaceOn n (ball z (a*r)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -(∑ i,⟪F i,derivCoordCLM i w⟫_ℝ))
    (B : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (G : Fin n → DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hB : ∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => A i j (ballHomeomorph z ha y))
    (hG : ∀ i,(G i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => a*F i (ballHomeomorph z ha y))
    (hv : ∀ i,(wkpCoordinateCLM (singleDerivIndex n i) v :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
        fun y => a*wkpCoordinateCLM (singleDerivIndex n i) u (ballHomeomorph z ha y)) :
    ∀ w : H10SpaceOn n (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) v w =
        -(∑ i,⟪G i,derivCoordCLM i w⟫_ℝ) := by
  apply actual_vector_divergence_equation_of_compact_tests B G v
  intro φ
  let ψ := scaledBallTestFunction z ha r φ
  have horig := hEq (testFunctionToH10 ψ)
  simp only [interiorVariableCoeffForm_testFunction_eq_integral,
    inner_deriv_testFunction_data_eq_integral] at horig ⊢
  have hterm (i j : Fin n) :
      (∫ y, B i j y * wkpCoordinateCLM (singleDerivIndex n j) v y *
        (∂[i] φ.1.toFun) y ∂domainMeasure n (ball 0 r)) =
      (a ^ 2 * (a ^ n)⁻¹) *
        ∫ x, A i j x * wkpCoordinateCLM (singleDerivIndex n j) u x *
          (∂[i] ψ.1.toFun) x ∂domainMeasure n (ball z (a * r)) := by
    calc
      _ = a ^ 2 * ∫ y in ball (0 : ℝ^n) r,
          A i j (ballHomeomorph z ha y) *
            wkpCoordinateCLM (singleDerivIndex n j) u (ballHomeomorph z ha y) *
            (∂[i] ψ.1.toFun) (ballHomeomorph z ha y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hB i j, hv j] with y hb hd
        rw [hb, hd, partialDeriv_scaledBallTestFunction]
        field_simp [ha.ne']
      _ = _ := by
        rw [integral_comp_ballHomeomorph_mul z ha r (fun x ↦
          A i j x * wkpCoordinateCLM (singleDerivIndex n j) u x *
            (∂[i] ψ.1.toFun) x)]
        exact (mul_assoc _ _ _).symm
  have hload (i : Fin n) :
      (∫ y,G i y*(∂[i] φ.1.toFun) y ∂domainMeasure n (ball 0 r)) =
        (a^2*(a^n)⁻¹)*
          ∫ x,F i x*(∂[i] ψ.1.toFun) x ∂domainMeasure n (ball z (a*r)) := by
    calc
      _ = a^2*∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          F i (ballHomeomorph z ha y)*
            (∂[i] ψ.1.toFun) (ballHomeomorph z ha y) := by
        rw [←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hG i] with y hy
        rw [hy,partialDeriv_scaledBallTestFunction]
        field_simp [ha.ne']
      _ = _ := by
        rw [integral_comp_ballHomeomorph_mul z ha r
          (fun x => F i x*(∂[i] ψ.1.toFun) x)]
        exact (mul_assoc _ _ _).symm
  simp only [hterm,←Finset.mul_sum,horig,hload]
  ring

theorem exists_actual_scaled_ball_vector_load_component
    {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (F : DerivLp n 2 (ball z (a*r))) {M : ℝ}
    (hF : ∀ᵐ x ∂domainMeasure n (ball z (a*r)),‖F x‖ ≤ M) :
    ∃ G : DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
        (fun y => a*F (ballHomeomorph z ha y)) ∧
      ∀ᵐ y ∂domainMeasure n (ball 0 r),‖G y‖ ≤ a*M := by
  let P : DerivLp n 2 (ball z (a*r)) →L[ℝ]
      DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    WeakChangeOfVariables.boundedPullbackCLM (p := 2) (F := ℝ)
      (contDiff_scaledBallChart z ha r 1) (contDiff_scaledBallChart_symm z ha r 1)
      isBounded_ball
  have hRep : (a • P F : DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
      =ᵐ[domainMeasure n (ball 0 r)] fun y => a*F (ballHomeomorph z ha y) := by
    filter_upwards [Lp.coeFn_smul a (P F),
      WeakChangeOfVariables.boundedPullbackLp_apply_ae
        (contDiff_scaledBallChart z ha r 1) (contDiff_scaledBallChart_symm z ha r 1)
        isBounded_ball F] with y hs hp
    exact hs.trans (congrArg (a*·) hp)
  refine ⟨a • P F,hRep,?_⟩
  filter_upwards [hRep,(ae_comp_ballHomeomorph_iff z ha r _).mpr hF] with y hy hfy
  rw [hy,norm_mul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left hfy ha.le

end WeightedCalderon.CriticalRegularity
