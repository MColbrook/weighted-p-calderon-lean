module
public import ActualCoordinateScalarPrimitive
import Mathlib.Tactic
/-! Actual coordinate segment geometry for the scalar-source primitive.
All norm and distance bounds are derived from true sparse Euclidean coordinates.
Mathlib/PDEAtlas split/join and Euclidean norm calculus reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace.Slices
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

def actualCoordinateScale (i : Fin (m+1)) (s : ℝ) (x : E) : E :=
  joinCoordinate i ((splitCoordinate i x).1,s*(splitCoordinate i x).2)

theorem actualCoordinateScale_selected (i : Fin (m+1)) (s : ℝ) (x : E) :
    actualCoordinateScale i s x i=s*x i := by
  simp only [actualCoordinateScale,joinCoordinate_apply_same,splitCoordinate_snd]

theorem actualCoordinateScale_sub (i : Fin (m+1)) (s : ℝ) (x y : E) :
    actualCoordinateScale i s (x-y)=
      actualCoordinateScale i s x-actualCoordinateScale i s y := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with (rfl | ⟨k,rfl⟩)
  · simp only [actualCoordinateScale_selected,PiLp.sub_apply]
    ring
  · simp only [actualCoordinateScale,joinCoordinate_apply_succAbove,
      splitCoordinate_fst_apply,PiLp.sub_apply]

theorem actualCoordinateScale_eq (i : Fin (m+1)) (s : ℝ) (x : E) :
    actualCoordinateScale i s x=x+(s-1)•EuclideanSpace.single i (x i) := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with (rfl | ⟨k,rfl⟩)
  · simp [actualCoordinateScale_selected,PiLp.add_apply,PiLp.smul_apply]
    <;> ring
  · simp [actualCoordinateScale,PiLp.add_apply,PiLp.smul_apply,i.succAbove_ne k]

theorem actualCoordinateScale_dist_le (i : Fin (m+1)) {s : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (x y : E) :
    dist (actualCoordinateScale i s x) (actualCoordinateScale i s y)≤2*dist x y := by
  have hS : ‖(s-1:ℝ)‖≤1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [hs.1,hs.2]
  change ‖actualCoordinateScale i s x-actualCoordinateScale i s y‖≤2*‖x-y‖
  rw [←actualCoordinateScale_sub,actualCoordinateScale_eq]
  calc
    _ ≤ ‖x-y‖+‖(s-1)•EuclideanSpace.single i ((x-y) i)‖ := norm_add_le _ _
    _ = ‖x-y‖+‖(s-1:ℝ)‖*‖(x-y) i‖ := by rw [norm_smul,PiLp.norm_single]
    _ ≤ ‖x-y‖+1*‖(x-y) i‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    _ ≤ 2*‖x-y‖ := by
      have hh := PiLp.norm_apply_le (x-y) i
      nlinarith only [hh]

theorem actualCoordinateScale_fix_zero_coordinate (i : Fin (m+1)) (s : ℝ)
    (P : E) (hP : P i=0) : actualCoordinateScale i s P=P := by
  rw [actualCoordinateScale_eq,hP]
  simp

end WeightedCalderon.CriticalRegularity
