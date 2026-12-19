module
public import ActualTransverseFourierOriginalOperator
public import ActualTransverseFourierScaledSecondTests
/-! SAME original compact-test scaled Hessian fields on every fixed-y1
coordinate slice. No derivative/field matching certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_original_bb_scaled_slice
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) :
    let e : Space 1 × Space m := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    actualScaledJointSecond h e e (actualProductCoordinateSlice m v a) =
      actualProductCoordinateSlice m
        (h^2 • actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2))
          (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v)) a := by
  dsimp only
  funext q
  unfold actualScaledJointSecond
  rw [actual_original_slice_bb_second]
  simp only [actualProductCoordinateSlice,smul_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul]
  rfl

theorem actual_original_tt_scaled_slice
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (i j : Fin m) :
    actualScaledJointSecond h (0,EuclideanSpace.basisFun (Fin m) ℝ j)
      (0,EuclideanSpace.basisFun (Fin m) ℝ i) (actualProductCoordinateSlice m v a) =
      actualProductCoordinateSlice m
        (h^2 • actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
          (actualComplexCoordinateTestDerivative (Fin.natAdd 2 j) v)) a := by
  funext q
  unfold actualScaledJointSecond
  rw [actual_original_slice_tt_second]
  simp only [actualProductCoordinateSlice,smul_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul]
  rfl

theorem actual_original_bt_scaled_slice
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    (h : ℝ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) (a : Space 1) (i : Fin m) :
    let e : Space 1 × Space m := (EuclideanSpace.basisFun (Fin 1) ℝ 0,0)
    actualScaledJointSecond h e (0,EuclideanSpace.basisFun (Fin m) ℝ i)
      (actualProductCoordinateSlice m v a) =
      actualProductCoordinateSlice m
        (h^2 • actualComplexCoordinateTestDerivative (Fin.natAdd 2 i)
          (actualComplexCoordinateTestDerivative (Fin.castAdd m (1 : Fin 2)) v)) a := by
  dsimp only
  funext q
  unfold actualScaledJointSecond
  rw [actual_original_slice_bt_second]
  simp only [actualProductCoordinateSlice,smul_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul]
  rfl

end WeightedCalderon.TransverseFourier
end
