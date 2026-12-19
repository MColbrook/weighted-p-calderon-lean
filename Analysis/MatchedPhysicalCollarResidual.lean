module
public import PhysicalMatchedMatrixTestForm
public import PhysicalH10ResidualDensity

/-! The physical split source law and literal coefficient matching prove
that the difference from the ACTUAL unshifted matrix Dirichlet inverse
is homogeneous against EVERY actual cut-off H01 test. Smooth physical
tests first identify the same native matrix form; genuine H01 density
then supplies all rough tests. A homogeneous/residual/kernel certificate
is never supplied. The source-only application discharges the physical
source-law input by the constructed enlarged H01 source factory.
Codex AI; actual tensor/matrix integral matching,
native Lax--Milgram source and pinned H01 density are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem matchedPhysicalSourceResidual_homogeneous_collar
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (W : Set (Space (m+1))) (hW : W⊆Dhat.carrier)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞
      (Dhat.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hAD : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),x∈W →
        A i j x=LinearizedLocal.coefficient p γ a i j x)
    (hAO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈W → A i j x=bE i j x)
    (Q : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hQ : ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
      (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1)))),
      tsupport φ.1.toFun⊆W →
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
        (gradient φ.1.toFun x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
      (∫ x,⟪wkpGradientCLM (Q F).val x,
        fluxDerivative p (γ x) (a x) (gradient φ.1.toFun x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
      ∫ x,F x*φ.1.toFun x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
    (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hσ : tsupport σ.toFun⊆W)
    (v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F)
      (cutoffH10 Dhat.carrier.isOpen σ v)=0 := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  let S := matrixDirichletSource (Nat.succ_pos m) Dhat.bounded A hA
  have ht (φ : TestFunctionOn (m+1) (Dhat.carrier : Set (Space (m+1))))
      (hφ : tsupport φ.1.toFun⊆W) :
      B (Q F) (testFunctionToH10 φ)=B (S F) (testFunctionToH10 φ) := by
    let ψ : TestFunctionOn (m+1) (univ : Set (Space (m+1))) := ⟨φ.1,subset_univ _⟩
    have hm := matched_physical_matrix_test_form D Dhat O hClosure hExterior
      p γ a W hW A bE hAD hAO (Q F).val ψ hφ
    have he := hm.2.2.trans (hQ F ψ hφ)
    have hs := matrixDirichletSource_weak (Nat.succ_pos m) Dhat.bounded A hA F
      (testFunctionToH10 φ)
    have hl := inner_base_testFunction_eq_integral F φ
    rw [loadFunctional_apply,hl] at hs
    exact he.trans hs.symm
  have hall := cutoffH10_form_eq_of_tests Dhat.carrier.isOpen B
    (Q F) (S F) W σ hσ ht v
  change B (Q F-S F) (cutoffH10 Dhat.carrier.isOpen σ v)=0
  rw [map_sub,ContinuousLinearMap.sub_apply,hall,sub_self]

end WeightedCalderon.PhysicalExterior
