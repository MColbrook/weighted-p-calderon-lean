module
public import PhysicalMatchedMatrixTestForm
public import FullPaperMatrixSourceBridge
/-! The literal physical split weak law becomes the actual local matrix
equation on the SAME window. All coefficients, loads, gradients and measures
are read directly; the compact support and null interface justify restriction. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem physical_split_source_local_matrix_integral
    (D Dhat : WeightedCalderon.WeakProblem.SmoothBoundedDomain (m+1))
    (O W : Opens X)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (p : ℝ) (γ : X→ℝ) (a : X→X) (hW : (W : Set X)⊆Dhat.carrier)
    (A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Dhat.carrier : Set X))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hAD : ∀ i j,∀ᵐ x ∂domainMeasure D.carrier,x∈W →
      A i j x=WeightedCalderon.LinearizedLocal.coefficient p γ a i j x)
    (hAO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈W → A i j x=bE i j x)
    (C : MatrixField (m+1))
    (hAC : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X),
      x∈W → A i j x=C x i j)
    (U : HkSpaceOn (m+1) 1 (Dhat.carrier : Set X))
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set X))
    (ψ : TestFunctionOn (m+1) (univ : Set X))
    (hψ : tsupport ψ.1.toFun⊆W)
    (hSplit :
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*(gradient ψ.1.toFun x) i
        ∂SobolevSpace.domainMeasure (m+1) (O : Set X))+
      (∫ x,⟪wkpGradientCLM U x,WeightedCalderon.fluxDerivative p (γ x) (a x)
        (gradient ψ.1.toFun x)⟫_ℝ ∂domainMeasure D.carrier)=
      ∫ x,F x*ψ.1.toFun x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)) :
    Integrable (matrixPairDensity C (wkpGradientCLM U) (gradient ψ.1.toFun))
      (domainMeasure W) ∧
    Integrable (fun x => F x*ψ.1.toFun x) (domainMeasure W) ∧
    (∫ x,matrixPairDensity C (wkpGradientCLM U) (gradient ψ.1.toFun) x
      ∂domainMeasure W)=∫ x,F x*ψ.1.toFun x ∂domainMeasure W := by
  let μ := SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)
  let v := testFunctionToWkp0 (k := 1) (p := (2 : ENNReal))
    (⟨ψ.1,hψ.trans hW⟩ : TestFunctionOn (m+1) (Dhat.carrier : Set X))
  let f : X→ℝ := fun x => ∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*
    (gradient ψ.1.toFun x) i
  have hForm := matrix_form_eq_gradient_sum A U v
  have hGrad : (wkpGradientCLM v.val : X→X)=ᵐ[μ] gradient ψ.1.toFun :=
    WeightedCalderon.AnchoredBall.smoothGraph_gradient_ae
      (Dhat.carrier : Set X) ψ.1.toFun ψ.1.contDiff ψ.1.hasCompactSupport
  have hAE :
      (fun x => ∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*(wkpGradientCLM v.val x) i)
        =ᵐ[μ] f := by
    filter_upwards [hGrad] with x hx
    change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*(wkpGradientCLM v.val x) i)=_
    rw [hx]
  have hInt := hForm.1.congr hAE
  have hFull := (hForm.2.trans (integral_congr_ae hAE)).symm.trans
    ((matched_physical_matrix_test_form D Dhat O hClosure hExterior
      p γ a (W : Set X) hW A bE hAD hAO U ψ hψ).2.2.trans hSplit)
  have hRestrict : μ.restrict (W : Set X)=domainMeasure W := by
    change (volume.restrict (Dhat.carrier : Set X)).restrict (W : Set X)=volume.restrict (W : Set X)
    rw [Measure.restrict_restrict W.isOpen.measurableSet,inter_eq_left.mpr hW]
  have hLocal : f=ᵐ[domainMeasure W]
      matrixPairDensity C (wkpGradientCLM U) (gradient ψ.1.toFun) := by
    have hRows := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (hAC i j).filter_mono (ae_mono (domainMeasure_le hW))
    filter_upwards [hRows,ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
    change (∑ i,∑ j,A i j x*(wkpGradientCLM U x) j*(gradient ψ.1.toFun x) i)=_
    simp only [matrixPairDensity]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i j hxW]
  have hZero (x : X) (hx : x∉W) : f x=0 := by
    have hg := physicalSmoothTest_gradient_zero_off_support (W : Set X) ψ hψ x hx
    simp only [f,hg,WithLp.ofLp_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have hfRestriction : (∫ x,f x ∂domainMeasure W)=∫ x,f x ∂μ := by
    rw [←hRestrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hZero
  have hLoadZero (x : X) (hx : x∉W) : F x*ψ.1.toFun x=0 := by
    have hz : ψ.1.toFun x=0 := by
      by_contra hn
      exact hx (hψ (subset_closure hn))
    rw [hz,mul_zero]
  have hLoadRestriction :
      (∫ x,F x*ψ.1.toFun x ∂domainMeasure W)=∫ x,F x*ψ.1.toFun x ∂μ := by
    rw [←hRestrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hLoadZero
  letI : IsFiniteMeasure μ := Dhat.domainMeasure_finite
  have hm : MemLp ψ.1.toFun 2 μ :=
    ψ.1.continuous.memLp_of_hasCompactSupport ψ.1.hasCompactSupport
  let Ψ := hm.toLp ψ.1.toFun
  have hLoadAE : (fun x => ⟪F x,Ψ x⟫_ℝ)=ᵐ[μ] fun x => F x*ψ.1.toFun x := by
    filter_upwards [hm.coeFn_toLp] with x hx
    change ⟪F x,Ψ x⟫_ℝ=F x*ψ.1.toFun x
    have hy : Ψ x=ψ.1.toFun x := hx
    rw [hy]
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  have hLoadInt : Integrable (fun x => F x*ψ.1.toFun x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) F Ψ).congr hLoadAE
  refine ⟨(hInt.mono_measure (domainMeasure_le hW)).congr hLocal,
    hLoadInt.mono_measure (domainMeasure_le hW),?_⟩
  exact (integral_congr_ae hLocal).symm.trans
    (hfRestriction.trans (hFull.trans hLoadRestriction.symm))
end PalomarPaper
