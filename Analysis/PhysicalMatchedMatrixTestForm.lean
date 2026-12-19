module
public import PhysicalInterfaceIntegralSplit
public import NativeMatrixGradientForm
public import SmoothTestRestriction

/-! Exact native matrix form from the physical two-side tensor integral.
The only matching inputs identify literal matrix COEFFICIENTS on the real
collar portions of the two open sides. They are not a residual equation
or a Green/regularity certificate. Outside the true smooth test support
its actual classical gradient vanishes. The actual null interface then
splits the whole enlarged-domain form, retaining genuine integrability.
Codex AI; attributed native matrix integral,
tensor symmetry, graph test and real measure proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem matched_physical_matrix_test_form
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (W : Set (Space (m+1))) (hW : W⊆Dhat.carrier)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞
      (Dhat.carrier : Set (Space (m+1))))
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hAD : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),x∈W →
        A i j x=LinearizedLocal.coefficient p γ a i j x)
    (hAO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈W → A i j x=bE i j x)
    (U : HkSpaceOn (m+1) 1 (Dhat.carrier : Set (Space (m+1))))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆W) :
    let v := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal))
      (⟨φ.1,hφ.trans hW⟩ : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))))
    Integrable (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*
      (gradient φ.1.toFun x) i)
      (SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) ∧
    Integrable (fun x => ⟪wkpGradientCLM U x,
      fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ)
      (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v =
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*(gradient φ.1.toFun x) i
        ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
      ∫ x,⟪wkpGradientCLM U x,
        fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier := by
  dsimp only
  let v := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal))
    (⟨φ.1,hφ.trans hW⟩ : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))))
  let f : Space (m+1) → ℝ := fun x => ∑ i,∑ j,A i j x*
    (wkpGradientCLM U x) j*(gradient φ.1.toFun x) i
  have hform := matrix_form_eq_gradient_sum A U v
  have hg : (wkpGradientCLM v.val : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
        gradient φ.1.toFun :=
    AnchoredBall.smoothGraph_gradient_ae
      (Dhat.carrier : Set (Space (m+1))) φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
  have htest :
      (fun x => ∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*(wkpGradientCLM v.val x) i)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))] f := by
    filter_upwards [hg] with x hx
    change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*(wkpGradientCLM v.val x) i)=_
    rw [hx]
  have hf := hform.1.congr htest
  have hfForm := hform.2.trans (integral_congr_ae htest)
  have hDDhat : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    subset_closure.trans hClosure
  have hODhat : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]
    exact sdiff_subset
  have hDrows := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hAD i j
  have hOrows := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hAO i j
  have hD :
      f=ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪wkpGradientCLM U x,
          fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ := by
    filter_upwards [hDrows] with x hx
    by_cases hxW : x∈W
    · change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*
        (gradient φ.1.toFun x) i)=_
      simp_rw [fun i j => hx i j hxW]
      exact (LinearizedLocal.matrix_bilinear
        (fluxDerivative p (γ x) (a x)) (wkpGradientCLM U x)
        (gradient φ.1.toFun x)).trans
          ((real_inner_comm _ _).trans
            (fluxDerivative_symmetric p (γ x) (a x)
              (wkpGradientCLM U x) (gradient φ.1.toFun x)).symm)
    · have hz := physicalSmoothTest_gradient_zero_off_support W φ hφ x hxW
      change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*
        (gradient φ.1.toFun x) i)=_
      rw [hz]
      simp only [WithLp.ofLp_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
        map_zero,inner_zero_right]
  have hO :
      f=ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*
          (gradient φ.1.toFun x) i := by
    filter_upwards [hOrows] with x hx
    by_cases hxW : x∈W
    · change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*
        (gradient φ.1.toFun x) i)=_
      simp_rw [fun i j => hx i j hxW]
    · have hz := physicalSmoothTest_gradient_zero_off_support W φ hφ x hxW
      change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*
        (gradient φ.1.toFun x) i)=
          ∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*(gradient φ.1.toFun x) i
      rw [hz]
      simp
  refine ⟨(hf.mono_measure (Measure.restrict_mono hODhat le_rfl)).congr hO,
    (hf.mono_measure (Measure.restrict_mono hDDhat le_rfl)).congr hD,?_⟩
  have hs := physicalInterface_integral_split D Dhat O hClosure hExterior f hf
  exact hfForm.trans (hs.trans (by
    rw [integral_congr_ae hD,integral_congr_ae hO,add_comm]
    rfl))

end WeightedCalderon.PhysicalExterior
