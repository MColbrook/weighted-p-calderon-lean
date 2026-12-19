module
public import ActualCoordinatePrimitiveHolder
import Mathlib.Tactic
/-! Compact coordinate-primitive Holder bounds from actual global Holder data.
All geometry and value budgets are derived from compactness. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_coordinate_primitive_holder_on_compact
    {m : ℕ} (i : Fin (m+1))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : Continuous f)
    {M γ : ℝ≥0} (hγ : γ≤1) (hHolder : HolderWith M γ f) :
    ∃ C : ℝ≥0, HolderOnWith C γ (actualCoordinatePrimitive i f) K := by
  obtain ⟨R,hR,hRoom⟩ := hK.isBounded.subset_ball_lt 1
    (0 : EuclideanSpace ℝ (Fin (m+1)))
  have hR0 : 0≤R := by linarith only [hR]
  have hNorm (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈K) : ‖x‖≤R := by
    exact (show ‖x‖<R by
      simpa only [mem_ball,dist_zero_right] using hRoom hx).le
  let W := closedBall (0 : EuclideanSpace ℝ (Fin (m+1))) (2*R)
  obtain ⟨B,hB⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (m+1))) (2*R)).exists_bound_of_continuousOn hf.continuousOn
  have hSegment : ∀ x∈K,∀ s∈Icc (0:ℝ) 1,actualCoordinateScale i s x∈W := by
    intro x hx s hs
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    have hh := actualCoordinateScale_dist_le i hs x 0
    have hZero : actualCoordinateScale i s (0 : EuclideanSpace ℝ (Fin (m+1)))=0 :=
      actualCoordinateScale_fix_zero_coordinate i s 0 rfl
    rw [hZero,dist_zero_right,dist_zero_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hNorm x hx) (by norm_num))
  have hHeight : ∀ x∈K,‖x i‖≤R := fun x hx =>
    (PiLp.norm_apply_le x i).trans (hNorm x hx)
  have hDiam : ∀ x∈K,∀ y∈K,dist x y≤2*R+1 := by
    intro x hx y hy
    have hh := dist_triangle x (0 : EuclideanSpace ℝ (Fin (m+1))) y
    rw [dist_zero_right,dist_zero_left] at hh
    linarith only [hh,hNorm x hx,hNorm y hy]
  refine ⟨Real.toNNReal (R*(M : ℝ)*(2:ℝ)^(γ : ℝ)+max B 0*(2*R+1)), ?_⟩
  exact actualCoordinatePrimitive_holderOn i f hf K W hγ hR0 (le_max_right _ _)
    (by linarith only [hR0]) hHeight hDiam hSegment (hHolder.holderOnWith W)
    (fun x hx => (hB x hx).trans (le_max_left _ _))

end WeightedCalderon.CriticalRegularity
