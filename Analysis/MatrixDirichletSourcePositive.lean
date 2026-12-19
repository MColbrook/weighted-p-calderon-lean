
module
public import NativeMatrixGradientForm
public import SmoothNegativeH10

/-! Genuine weak maximum principle and positivity of the ACTUAL generic unshifted matrix Dirichlet inverse. Any essentially bounded AEUniformlyElliptic matrix is allowed; no DJ, symmetry, coefficient smoothness or inverse-positivity premise. The actual negative H10 probe/chain rule and proved Poincare coercivity imply positivity. Codex AI adapts own WeakSourceNonnegative; actual matrix inverse is by Codex AI. PDEAtlas Apache-2.0 composition/coercivity and pinned OpenAICalderon BSD-3-Clause GreenInversePositivity strategy are attributed. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem nonnegative_of_matrix_source
    (hn : 0 < n) (Ω : Set (Space n)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (F : DerivLp n 2 Ω)
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,0 ≤ F x)
    (U : H¹₀(Ω))
    (hweak : ∀ W : H¹₀(Ω),
      variableCoeffForm (multiplicationCoefficientOperator A) U W = loadFunctional F W) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,0 ≤ wkpBaseCoordinateCLM U.val x := by
  classical
  obtain ⟨κ,hκ,hcoer⟩ := variableCoeffForm_isCoercive hn hΩb
    (multiplicationCoefficientOperator A) (integratedElliptic_multiplication_of_ae A hA)
  obtain ⟨ψ,hψ,hzero,hnonpos,hneg,hslope,hcompose⟩ :=
    exists_smooth_negative_H10_tests Ω hΩ.measurableSet
  obtain ⟨V,hbase,hgrad⟩ := hcompose U
  let e (u : H¹(Ω)) (v : H¹₀(Ω)) (x : Space n) :=
    ∑ i,∑ j,A i j x * (wkpGradientCLM u x) j * (wkpGradientCLM v.val x) i
  have hVV := matrix_form_eq_gradient_sum A V.val V
  have hUV := matrix_form_eq_gradient_sum A U.val V
  have hpoint : e V.val V ≤ᵐ[SobolevSpace.domainMeasure n Ω] e U.val V := by
    filter_upwards [hgrad,hA.2] with x hx hxA
    let b := wkpGradientCLM U.val x
    let s := deriv ψ (wkpBaseCoordinateCLM U.val x)
    let Q := ∑ i,∑ j,A i j x * b j * b i
    have hs : 0 ≤ s ∧ s ≤ 1 := hslope _
    have hgi (i : Fin n) : (wkpGradientCLM V.val x) i = s*b i := by
      simpa only [s,b,PiLp.smul_apply,smul_eq_mul] using
        congrArg (fun z : Space n => z i) hx
    have hpos : 0 ≤ Q :=
      (mul_nonneg hA.1.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i))).trans
        (hxA (fun i => b i))
    have hss : s*s ≤ s := by nlinarith [hs.1,hs.2]
    have he1 : e V.val V x = (s*s)*Q := by
      change (∑ i,∑ j,A i j x * (wkpGradientCLM V.val x) j *
        (wkpGradientCLM V.val x) i) = _
      simp_rw [hgi]
      dsimp only [Q]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have he2 : e U.val V x = s*Q := by
      change (∑ i,∑ j,A i j x * b j * (wkpGradientCLM V.val x) i) = _
      simp_rw [hgi]
      dsimp only [Q]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he1,he2]
    exact mul_le_mul_of_nonneg_right hss hpos
  have hload : (∫ x,F x*wkpBaseCoordinateCLM V.val x
      ∂SobolevSpace.domainMeasure n Ω) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hF,hbase] with x hx hb
    rw [hb]
    exact mul_nonpos_of_nonneg_of_nonpos hx (hnonpos _)
  have hB : variableCoeffForm (multiplicationCoefficientOperator A) V V ≤ 0 := by
    calc
      _ = ∫ x,e V.val V x ∂SobolevSpace.domainMeasure n Ω := hVV.2
      _ ≤ ∫ x,e U.val V x ∂SobolevSpace.domainMeasure n Ω :=
        integral_mono_ae hVV.1 hUV.1 hpoint
      _ = loadFunctional F V := hUV.2.symm.trans (hweak V)
      _ = ∫ x,F x*wkpBaseCoordinateCLM V.val x
          ∂SobolevSpace.domainMeasure n Ω := loadFunctional_eq_integral F V
      _ ≤ 0 := hload
  have hVzero : V = 0 := by
    by_contra hV
    have hnV : 0 < ‖V‖ := norm_pos_iff.mpr hV
    have hpos := mul_pos (mul_pos hκ hnV) hnV
    exact (not_lt_of_ge ((hcoer V).trans hB)) hpos
  have hVbase : (wkpBaseCoordinateCLM V.val : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] fun _ => 0 := by
    rw [hVzero]
    exact Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n Ω)
  filter_upwards [hbase,hVbase] with x hx hz
  by_contra hbad
  have hlt : wkpBaseCoordinateCLM U.val x < 0 := lt_of_not_ge hbad
  have hψzero : ψ (wkpBaseCoordinateCLM U.val x) = 0 := hx.symm.trans hz
  exact (hneg _ hlt).ne hψzero

theorem matrixDirichletSource_nonnegative
    (hn : 0 < n) (Ω : Set (Space n)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (F : DerivLp n 2 Ω)
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,0 ≤ F x) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,
      0 ≤ wkpBaseCoordinateCLM (matrixDirichletSource hn hΩb A hA F).val x := by
  exact nonnegative_of_matrix_source hn Ω hΩ hΩb A hA F hF _
    (matrixDirichletSource_weak hn hΩb A hA F)

end WeightedCalderon.GreenSource
end
