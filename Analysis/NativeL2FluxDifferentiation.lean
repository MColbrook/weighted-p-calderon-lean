module
public import NativeH1FluxDifferentiation
public import PDE.Spaces.Sobolev.Calculus.Divergence.Functional

/-! Genuine weak differentiation with a scalar L2 source.
Actual H1 flux rows and the original all-H10 equation imply the literal
inhomogeneous differentiated equation against EVERY H10 test. Smooth
compact derivative tests, true weak-row integration by parts and genuine
H10 density are proved; no derivative, continuity or H1 certificate is
required of the scalar source. No boundary integration term or
zero-extended PDE is asserted.
Reuse: Codex AI's NativeH1FluxDifferentiation,
including its actual weak-row/mixed-test argument; PDEAtlas Team,
Apache-2.0, immutable 5667695a5658fd715b2b0066e961f33fe056b258,
for actual graphs, weak derivative integration by parts and H10 density.
New inhomogeneous assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem native_H1_flux_derivative_test_pairing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : WkpSpaceOn n 1 2 Ω) (φ : TestFunctionOn n Ω) (i k : Fin n) :
    ⟪wkpBaseCoordinateCLM Q,derivCoordCLM i (testFunctionToH10 (φ.iteratedPartialDeriv [k]))⟫_ℝ =
      -⟪wkpCoordinateCLM (singleDerivIndex n k) Q,derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ := by
  rw [inner_deriv_testFunction_data_eq_integral,inner_deriv_testFunction_data_eq_integral]
  have hw : HasWeakDerivativeOn Ω [k]
      (wkpBaseCoordinateCLM Q) (wkpCoordinateCLM (singleDerivIndex n k) Q) := by
    simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
      Q.property (singleDerivIndex n k)
  have hc : ∂[i] (φ.iteratedPartialDeriv [k]).1.toFun=∂[k] (φ.iteratedPartialDeriv [i]).1.toFun := by
    have h := iteratedPartialDeriv_congr_perm_smooth φ.1.contDiff (List.Perm.swap i k [])
    rw [TestFunctionOn.iteratedPartialDeriv_toFun,TestFunctionOn.iteratedPartialDeriv_toFun]
    simpa only [iteratedPartialDeriv,TestFunction.toFun_eq_coe] using h.symm
  rw [hc]
  simpa only [TestFunctionOn.iteratedPartialDeriv_toFun,iteratedPartialDeriv,
    List.length_cons,List.length_nil,Nat.zero_add,pow_one,neg_one_mul] using
      hw (φ.iteratedPartialDeriv [i]).1 (φ.iteratedPartialDeriv [i]).2

 theorem native_L2_load_derivative_test_pairing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : DerivLp n 2 Ω) (φ : TestFunctionOn n Ω) (k : Fin n) :
    ⟪f,baseCoordCLM (testFunctionToH10 (φ.iteratedPartialDeriv [k]))⟫_ℝ =
      ⟪f,derivCoordCLM k (testFunctionToH10 φ)⟫_ℝ := by
  rw [inner_base_testFunction_eq_integral,inner_deriv_testFunction_data_eq_integral]
  rfl

 theorem native_H1_L2_weak_pairing_differentiated {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (hQ : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (k : Fin n) (v : H10SpaceOn n Ω) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),derivCoordCLM i v⟫_ℝ)=
      -⟪f,derivCoordCLM k v⟫_ℝ := by
  let q := fun i => wkpCoordinateCLM (singleDerivIndex n k) (Q i)
  let L : H10SpaceOn n Ω →L[ℝ] ℝ :=
    weakDivergenceFunctional q 0+(innerSL ℝ f).comp (derivCoordCLM k)
  have heval (w : H10SpaceOn n Ω) :
      L w=(∑ i,⟪q i,derivCoordCLM i w⟫_ℝ)+⟪f,derivCoordCLM k w⟫_ℝ := by
    simp only [L,ContinuousLinearMap.add_apply,weakDivergenceFunctional_apply,
      ContinuousLinearMap.comp_apply,inner_zero_left,sub_zero]
    rfl
  have hz : L v=0 := by
    refine DenseRange.induction_on denseRange_testFunctionToH10Linear v ?_ ?_
    · exact isClosed_eq L.continuous continuous_const
    · intro φ
      have ht := hQ (testFunctionToH10 (φ.iteratedPartialDeriv [k]))
      simp_rw [native_H1_flux_derivative_test_pairing] at ht
      rw [native_L2_load_derivative_test_pairing] at ht
      rw [heval]
      change (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ)+
        ⟪f,derivCoordCLM k (testFunctionToH10 φ)⟫_ℝ=0
      rw [Finset.sum_neg_distrib] at ht
      linarith
  rw [heval] at hz
  change (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),derivCoordCLM i v⟫_ℝ)+
    ⟪f,derivCoordCLM k v⟫_ℝ=0 at hz
  linarith

end WeightedCalderon.Extension
