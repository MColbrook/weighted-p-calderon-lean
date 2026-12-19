module
public import NativeL2FluxDifferentiation

/-! Actual H1/H10 integration by parts, with no boundary regularity or
trace interpretation of the H1 coefficient. The genuine weak graph and
compact tests give the identity; native H10 density extends it to all tests.
Codex AI; attributed native weak-derivative and density proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem native_H1_H10_integration_by_parts
    (Q : H¹(Ω)) (k : Fin n) (V : H10SpaceOn n Ω) :
    ⟪wkpBaseCoordinateCLM Q,derivCoordCLM k V⟫_ℝ=
      -⟪wkpCoordinateCLM (singleDerivIndex n k) Q,baseCoordCLM V⟫_ℝ := by
  let L : H10SpaceOn n Ω →L[ℝ] ℝ :=
    (innerSL ℝ (wkpBaseCoordinateCLM Q)).comp (derivCoordCLM k)+
      (innerSL ℝ (wkpCoordinateCLM (singleDerivIndex n k) Q)).comp baseCoordCLM
  have heval (v : H10SpaceOn n Ω) :
      L v=⟪wkpBaseCoordinateCLM Q,derivCoordCLM k v⟫_ℝ+
        ⟪wkpCoordinateCLM (singleDerivIndex n k) Q,baseCoordCLM v⟫_ℝ := rfl
  have hz : L V=0 := by
    refine DenseRange.induction_on denseRange_testFunctionToH10Linear V ?_ ?_
    · exact isClosed_eq L.continuous continuous_const
    · intro φ
      have hw : HasWeakDerivativeOn Ω [k]
          (wkpBaseCoordinateCLM Q) (wkpCoordinateCLM (singleDerivIndex n k) Q) := by
        simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,
          wkpCoordinateCLM_apply] using Q.property (singleDerivIndex n k)
      have ht :
          (∫ x,wkpBaseCoordinateCLM Q x*(∂[k] φ.1.toFun) x
            ∂domainMeasure n Ω)=
          -(∫ x,wkpCoordinateCLM (singleDerivIndex n k) Q x*φ.1.toFun x
            ∂domainMeasure n Ω) := by
        simpa only [iteratedPartialDeriv,List.length_cons,List.length_nil,
          Nat.zero_add,pow_one,neg_one_mul] using hw φ.1 φ.2
      rw [heval]
      change ⟪wkpBaseCoordinateCLM Q,derivCoordCLM k (testFunctionToH10 φ)⟫_ℝ+
        ⟪wkpCoordinateCLM (singleDerivIndex n k) Q,baseCoordCLM (testFunctionToH10 φ)⟫_ℝ=0
      rw [inner_deriv_testFunction_data_eq_integral,inner_base_testFunction_eq_integral]
      linarith
  rw [heval] at hz
  linarith

end WeightedCalderon.CriticalRegularity
