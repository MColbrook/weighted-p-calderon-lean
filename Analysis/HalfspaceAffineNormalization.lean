module

public import NativeH1AffineEquation

/-! Literal local identities for compact affine normalization.
A genuine compact smooth H1 state is one on the actual open window.
Its derivatives vanish there, and the displayed global L2 load correction
vanishes on that same window. There is no infinite-volume constant state
and no altered local equation assumed. Codex AI;
reuses genuine native test rows and Mathlib AE/finite-sum calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem native_affine_state_base_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U H : WkpSpaceOn n 1 2 Ω) (k t : ℝ) :
    (wkpBaseCoordinateCLM (t • (U-k • H)) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω]
        fun x => t*(wkpBaseCoordinateCLM U x-k*wkpBaseCoordinateCLM H x) := by
  rw [map_smul,map_sub,map_smul]
  filter_upwards [Lp.coeFn_smul t (wkpBaseCoordinateCLM U-k • wkpBaseCoordinateCLM H),
    Lp.coeFn_sub (wkpBaseCoordinateCLM U) (k • wkpBaseCoordinateCLM H),
    Lp.coeFn_smul k (wkpBaseCoordinateCLM H)] with x ht hs hk
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at ht hs hk
  rw [ht,hs,hk]

theorem native_affine_load_zero_window_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → DerivLp n 2 Ω) (H : WkpSpaceOn n 1 2 Ω)
    (O : Set (EuclideanSpace ℝ (Fin n)))
    (hH : ∀ j,∀ᵐ x ∂domainMeasure n Ω,x∈O →
      wkpCoordinateCLM (singleDerivIndex n j) H x=0) (k t : ℝ) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,x∈O →
      nativeAffineEquationLoad A F H k t i x=t*F i x := by
  classical
  let X : DerivLp n 2 Ω :=
    ∑ j,multiplicationCoefficientOperator A i j (wkpCoordinateCLM (singleDerivIndex n j) H)
  have hsum : (X : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => ∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex n j) H) x :=
    Lp.coeFn_fun_finsetSum Finset.univ _
  have hz : ∀ᵐ x ∂domainMeasure n Ω,x∈O → X x=0 := by
    filter_upwards [hsum,ae_all_iff.mpr hH,
      ae_all_iff.mpr (fun j => multiplicationCoefficientOperator_apply_ae
        A i j (wkpCoordinateCLM (singleDerivIndex n j) H))] with x hs hh hm hx
    rw [hs]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hm j,hh j hx,mul_zero]
  change ∀ᵐ x ∂domainMeasure n Ω,x∈O → (t • F i+(t*k) • X) x=t*F i x
  filter_upwards [hz,Lp.coeFn_add (t • F i) ((t*k) • X),
    Lp.coeFn_smul t (F i),Lp.coeFn_smul (t*k) X] with x hh ha hf hx he
  rw [ha,Pi.add_apply,hf,hx,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hh he]
  ring

theorem halfspace_test_affine_normalization_core {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hone : ∀ x∈O,η.toFun x=1)
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k t : ℝ) :
    let H := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V := t • (U-k • H);
    (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈O →
      wkpBaseCoordinateCLM V x=t*(wkpBaseCoordinateCLM U x-k)) ∧
    (∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈O →
      nativeAffineEquationLoad A F H k t i x=t*F i x) := by
  classical
  dsimp only
  let H := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  have hrow : ∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈O →
      wkpCoordinateCLM (singleDerivIndex (m+1) j) H x=0 := by
    intro j
    filter_upwards [halfspace_native_test_first_row_ae η j] with x hh hx
    change wkpCoordinateCLM (singleDerivIndex (m+1) j) H x=PDE.partialDeriv j η.toFun x at hh
    rw [hh]
    have he : η.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hO.mem_nhds hx) (fun y hy => hone y hy)
    have hdf : fderiv ℝ η.toFun x=0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) x).fderiv
    change fderiv ℝ η.toFun x (EuclideanSpace.single j 1)=0
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ =>
      L (EuclideanSpace.single j 1)) hdf
  refine ⟨?_,fun i => native_affine_load_zero_window_ae A F H O hrow k t i⟩
  filter_upwards [native_affine_state_base_ae U H k t,halfspace_native_test_base_ae η]
    with x hb hh hx
  change wkpBaseCoordinateCLM H x=η.toFun x at hh
  rw [hb,hh,hone x hx,mul_one]

end WeightedCalderon.CriticalRegularity
