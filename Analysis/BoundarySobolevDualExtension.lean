module
public import ActualBoundaryIntegerSobolev
public import Mathlib.Analysis.InnerProductSpace.Dual
/-! Quantitative real duality for the SAME smoothing operator.
Negative spaces are full strong duals of the actual positive graph spaces.
The dual operator is genuinely bounded, and its identification with the
original symmetric response is proved by the literal L2 pairing.
Codex AI; Mathlib dual and Riesz calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.BoundarySobolev
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {E H X : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

def strongDualPullback (L : E →L[ℝ] H) : StrongDual ℝ H →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E H ℝ).flip L

def l2ToSobolevDual (b : H →L[ℝ] X) : X →L[ℝ] StrongDual ℝ H :=
  (strongDualPullback b).comp (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap

theorem l2ToSobolevDual_apply (b : H →L[ℝ] X) (x : X) (h : H) :
    l2ToSobolevDual b x h=inner ℝ x (b h) := rfl

theorem exists_bounded_dual_smoothing_extension
    (V : E →L[ℝ] X) (b : H →L[ℝ] X)
    (T : X →L[ℝ] X) (L : E →L[ℝ] H)
    (hL : ∀ e,b (L e)=T (V e))
    (hSym : ∀ e f,inner ℝ (T (V e)) (V f)=inner ℝ (T (V f)) (V e)) :
    ∃ D : StrongDual ℝ H →L[ℝ] StrongDual ℝ E,
      (∀ F e,D F e=F (L e)) ∧
      (∀ e f,D (l2ToSobolevDual b (V e)) f=
        inner ℝ (T (V e)) (V f)) ∧
      ∃ C : ℝ,0<C ∧ ∀ F,‖D F‖≤C*‖F‖ := by
  refine ⟨(strongDualPullback L),fun _ _ => rfl,?_,‖(strongDualPullback L)‖+1,by positivity,fun F => ?_⟩
  · intro e f
    change inner ℝ (V e) (b (L f))=_
    rw [hL f,real_inner_comm,hSym f e]
  · exact ((strongDualPullback L).le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (norm_nonneg F))

end WeightedCalderon.BoundarySobolev
end
