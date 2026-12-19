module
public import InteriorVectorCutoffL2Budgets
public import AdmissibleCutoffSobolev

/-! Genuine interior positive-part Caccioppoli for bounded VECTOR divergence
loads. Actual compact tests supply H10, so no boundary trace assumption appears.
Only the attained positive set uses the true coefficient; the uniform clipped
matrix agrees there. The actual localized L2 moment and true superlevel measure
are retained, with no derivative of the load or coefficient.
Codex AI; attributed HalfspaceVectorCaccioppoli algebra, PDEAtlas actual
positive-part/cutoff calculus and Mathlib finite Hilbert/measure estimates. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_interior_positive_vector_caccioppoli
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A D : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hD : AEUniformlyElliptic D α) (hSym : AESymmetricCoefficient D)
    (F : Fin n → DerivLp n 2 Ω) (U : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ))
    (hMatch : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM U x → A i j x=D i j x)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hηΩ : tsupport η.toFun ⊆ Ω) (hη : ∀ x,0 ≤ η x ∧ η x ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (hμE : domainMeasure n Ω E ≠ ∞) (hηE : tsupport η.toFun ⊆ E)
    (K : ℝ) (hK : 0 ≤ K) (hCutoff : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ K)
    (M : Fin n → ℝ) (hM : ∀ j,0 ≤ M j)
    (hF : ∀ j,∀ᵐ x ∂domainMeasure n Ω,‖F j x‖ ≤ M j) :
    let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
    α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*K^2*
        (∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure n Ω)+
      24*(∑ j,(M j)^2)*(domainMeasure n Ω).real
        (E ∩ {x | 0 < wkpBaseCoordinateCLM U x}) := by
  let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U
  let μ := domainMeasure n Ω
  let e := μ.real (E ∩ {x | 0 < wkpBaseCoordinateCLM U x})
  let I := ∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂μ
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let X : Fin n → DerivLp n 2 Ω := fun i =>
    q • wkpCoordinateCLM (singleDerivIndex n i) T
  let Y : Fin n → DerivLp n 2 Ω := fun i =>
    partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T
  let v := cutoffH1ToH10 hΩ.isOpen η hηΩ T
  have he := actual_interior_positive_vector_energy A D hD hSym F U hEq hMatch η hηΩ
  change α^2*(∑ i,‖X i‖^2) ≤ 8*α*nativeMatrixBilinear D Y Y+
    12*(∑ j,‖(q • interiorPositiveLoad U (F j) : DerivLp n 2 Ω)‖^2)+
      2*α^2*(∑ j,‖Y j‖^2) at he
  have hLoad : (∑ j,‖(q • interiorPositiveLoad U (F j) : DerivLp n 2 Ω)‖^2) ≤
      (∑ j,(M j)^2)*e := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      actual_interior_cutoff_positive_load_norm_sq_le (F j) U (M j) (hM j)
        (hF j) η hη E hE hμE hηE
  have hcut := native_admissible_cutoff_gradient_sq_le η T v rfl
  have hcutα := mul_le_mul_of_nonneg_left hcut (sq_nonneg α)
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    α^2*(2*(∑ i,‖X i‖^2)+2*(∑ i,‖Y i‖^2)) at hcutα
  have hα : 0 < α := hD.1
  have hMatrix := mul_le_mul_of_nonneg_left
    (native_matrix_bilinear_le_coefficient_sum D Y) (by positivity : 0 ≤ 16*α)
  have hCore : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*(∑ i,‖Y i‖^2)+
        24*(∑ j,(M j)^2)*e := by
    nlinarith only [he,hLoad,hcutα,hMatrix]
  have hY (i : Fin n) : ‖Y i‖^2 ≤ K^2*I :=
    actual_cutoff_derivative_local_L2_moment_bound T η E hE hηE K hK hCutoff i
  have hSum : (∑ i,‖Y i‖^2) ≤ n*K^2*I :=
    (Finset.sum_le_sum (fun i _ => hY i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
      ring)
  have hCoef : 0 ≤ 16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2 := by positivity
  have hBudget := mul_le_mul_of_nonneg_left hSum hCoef
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*K^2*I+
      24*(∑ j,(M j)^2)*e
  calc
    _ ≤ (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*(∑ i,‖Y i‖^2)+
        24*(∑ j,(M j)^2)*e := hCore
    _ ≤ (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*(n*K^2*I)+
        24*(∑ j,(M j)^2)*e := by linarith only [hBudget]
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
