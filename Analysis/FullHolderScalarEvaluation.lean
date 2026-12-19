module
public import FullHolderScalarAlgebraCharacterization
/-! Bounded actual evaluation on the full Holder algebra and exact norm of
its unit. These are the maps used to read genuine Banach power series
pointwise. New: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]
local instance : NormedRing HolderPlaneOperator := inferInstance
local instance : NormedAlgebra ℝ HolderPlaneOperator := inferInstance

def holderScalarEvalAlgHom (a : ℝ) (x : X) : HolderScalar X a →ₐ[ℝ] ℝ where
  toFun := fun f => holderScalarValue X f x
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intro f g; rfl
  map_mul' := by intro f g; rfl
  commutes' := by intro t; rfl

def holderScalarEvalCLM (a : ℝ) (x : X) : HolderScalar X a →L[ℝ] ℝ :=
  (holderScalarEvalAlgHom X a x).toLinearMap.mkContinuous 1 (by
    intro f
    change ‖holderScalarValue X f x‖≤1*‖f‖
    simpa only [one_mul] using holderScalar_value_bound X f x)

@[simp] theorem holderScalarEvalCLM_apply (a : ℝ) (x : X) (f : HolderScalar X a) :
    holderScalarEvalCLM X a x f=holderScalarValue X f x := rfl

instance holderScalarNormOneClass (a : ℝ) [Nonempty X] :
    NormOneClass (HolderScalar X a) where
  norm_one := by
    apply le_antisymm
    · change max ‖(1 : X →ᵇ ℝ)‖
        ‖(1 : HolderOffDiagonal X →ᵇ HolderPlaneOperator)‖ ≤ 1
      apply max_le
      · simp
      · apply (BoundedContinuousFunction.norm_le zero_le_one).2
        intro p
        simp
    · obtain ⟨x⟩ := ‹Nonempty X›
      simpa using holderScalar_value_bound X (1 : HolderScalar X a) x

theorem holderScalarOfHolder0_norm_le {a : ℝ} (f : Holder0 X ℝ a) :
    ‖holderScalarOfHolder0 X f‖ ≤ 2*‖f‖ := by
  change max ‖f.val.1‖ ‖(holderScalarOfHolder0 X f).val.2‖ ≤ 2*‖f‖
  apply max_le
  · have hf : ‖f.val.1‖≤‖f‖ := le_max_left _ _
    exact hf.trans (by nlinarith [norm_nonneg f])
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro p
    change ‖holderTriangle (f.val.1 p.val.1) (f.val.1 p.val.2) (f.val.2 p)‖≤_
    exact holderTriangle_norm_bound _ _ _ _ (norm_nonneg _)
      (holder0_value_bound X ℝ f p.val.1) (holder0_value_bound X ℝ f p.val.2)
      ((f.val.2.norm_coe_le_norm p).trans (le_max_right _ _))

end WeightedCalderon.HolderBanach
end
