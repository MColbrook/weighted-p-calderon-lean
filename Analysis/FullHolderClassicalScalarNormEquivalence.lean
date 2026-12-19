module
public import FullHolderScalarEvaluation
public import Mathlib.Analysis.Normed.Operator.Banach
/-! The full scalar Holder Banach algebra has exactly the classical
sup-value / sup-divided-difference topology. The actual identity is a
continuous linear equivalence, with explicit norm comparison factors 2
and 1. This is the full big Holder space. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (X : Type u) [MetricSpace X] (a : ℝ)

def holder0ToScalarCLM : Holder0 X ℝ a →L[ℝ] HolderScalar X a :=
  ({toFun := holderScalarOfHolder0 X
    map_add' := by
      intro f g
      apply holderScalar_value_injective X a
      funext x
      rfl
    map_smul' := by
      intro t f
      apply holderScalar_value_injective X a
      funext x
      rfl} : Holder0 X ℝ a →ₗ[ℝ] HolderScalar X a).mkContinuous 2
        (holderScalarOfHolder0_norm_le X)

theorem holder0ToScalarCLM_injective : Function.Injective (holder0ToScalarCLM X a) := by
  intro f g heq
  apply holder0_value_injective X ℝ a
  funext x
  exact congrArg (fun F : HolderScalar X a => holderScalarValue X F x) heq

theorem holder0ToScalarCLM_surjective : Function.Surjective (holder0ToScalarCLM X a) := by
  intro F
  let Q := holder0OfBounds X ℝ a (holderScalarValue X F) F.val.1.continuous
    ‖F‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
      (holderScalar_value_bound X F) (holderScalar_difference_bound X F)
  refine ⟨Q,?_⟩
  apply holderScalar_value_injective X a
  funext x
  rfl

def holder0ScalarContinuousLinearEquiv : Holder0 X ℝ a ≃L[ℝ] HolderScalar X a :=
  ContinuousLinearEquiv.ofBijective (holder0ToScalarCLM X a)
    (LinearMap.ker_eq_bot.mpr (holder0ToScalarCLM_injective X a))
    (LinearMap.range_eq_top.mpr (holder0ToScalarCLM_surjective X a))

theorem holder0ScalarContinuousLinearEquiv_norm (Q : Holder0 X ℝ a) :
    ‖holder0ScalarContinuousLinearEquiv X a Q‖≤2*‖Q‖ :=
  holderScalarOfHolder0_norm_le X Q

theorem holder0ScalarContinuousLinearEquiv_symm_norm (F : HolderScalar X a) :
    ‖(holder0ScalarContinuousLinearEquiv X a).symm F‖≤‖F‖ := by
  let Q := holder0OfBounds X ℝ a (holderScalarValue X F) F.val.1.continuous
    ‖F‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
      (holderScalar_value_bound X F) (holderScalar_difference_bound X F)
  have hQ : holder0ScalarContinuousLinearEquiv X a Q=F := by
    apply holderScalar_value_injective X a
    funext x
    rfl
  conv_lhs => rw [←hQ,(holder0ScalarContinuousLinearEquiv X a).symm_apply_apply]
  exact (holder0OfBounds_norm_le X ℝ a (holderScalarValue X F) F.val.1.continuous
    ‖F‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
      (holderScalar_value_bound X F) (holderScalar_difference_bound X F)).trans_eq
        (max_self _)

end WeightedCalderon.HolderBanach
end
