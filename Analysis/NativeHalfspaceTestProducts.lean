module

public import NativeTailTracePairing
public import FiniteSupportL2Pairing

/-! Literal compact native test graph products and normal weak rows.
Actual smooth-to-native coordinate identification and genuine L2
representatives move a compact multiplier across the real pairing.
There is no supplied graph representative or trace estimate.
Codex AI; attributed native graph/Mathlib L2 calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_native_test_base_ae {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    (wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] η.toFun := by
  simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
    baseIndex_toList,PDE.iteratedPartialDeriv] using
    halfspace_globalTest_coordinate_ae η (baseIndex (m+1) 1)

theorem halfspace_native_test_first_row_ae {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i)
      (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] PDE.partialDeriv i η.toFun := by
  simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv] using
    halfspace_globalTest_coordinate_ae η (singleDerivIndex (m+1) i)

theorem halfspace_native_test_product_pairing {m : ℕ}
    (X : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (η ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    let V := globalTestFunctionToUpperH1Linear m ⟨TestFunction.mul η ψ,subset_univ _⟩
    let W := globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩;
    ⟪X,wkpBaseCoordinateCLM V⟫_ℝ=
      ⟪wkpBaseCoordinateCLM W,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • X⟫_ℝ := by
  dsimp only
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [halfspace_native_test_base_ae (TestFunction.mul η ψ),
    halfspace_native_test_base_ae ψ,testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η,
    Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η) X] with x hv hw hη hm
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hv,hm,hw]
  simp only [Pi.smul_apply,smul_eq_mul]
  change (η.toFun x*ψ.toFun x)*X x=
    (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η x*X x)*ψ.toFun x
  rw [hη]
  ring

theorem halfspace_native_test_plateau_pairing {m : ℕ}
    (X : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hχ : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1) :
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let W := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩;
    ⟪X,wkpBaseCoordinateCLM V⟫_ℝ=
      ⟪wkpBaseCoordinateCLM W,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η • X⟫_ℝ := by
  dsimp only
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [halfspace_native_test_base_ae η,halfspace_native_test_base_ae χ,
    testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) η,
    Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η) X] with x hv hw hη hm
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hv,hm,hw]
  simp only [Pi.smul_apply,smul_eq_mul]
  change η.toFun x*X x=
    (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η x*X x)*χ.toFun x
  rw [hη]
  by_cases hz : η.toFun x=0
  · rw [hz,zero_mul,zero_mul]
  · rw [hχ x hz,mul_one]

end WeightedCalderon.CriticalRegularity
