module
public import ActualCoordinatePrimitiveHolder
public import ActualFlatLinearBoundaryGradient
import Mathlib.Tactic
/-! The actual normal primitive of a scalar Holder source is Holder with the
SAME exponent on a true flat halfball. Segment inclusion, source bounds,
coordinate height and diameter are all derived from the original data.
The displayed constant is literal. Mathlib/PDEAtlas and reviewed primitive/
Euclidean geometry are reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.Slices
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem actual_normal_primitive_holderOn_flat_halfball
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (f : E→ℝ) (hf : Continuous f) {K γ : ℝ≥0} (hγ : γ≤1)
    (hHolder : HolderOnWith K γ f (nativeClosedUpperBall P (4*R))) :
    HolderOnWith
      (Real.toNNReal (R*(K : ℝ)*(2:ℝ)^(γ : ℝ)+
        (‖f P‖+(K : ℝ)*(4*R)^(γ : ℝ))*(2*R+1))) γ
      (actualCoordinatePrimitive (PDE.Common.lastIndex (n := m+1)) f)
      (nativeClosedUpperBall P R) := by
  let B := ‖f P‖+(K : ℝ)*(4*R)^(γ : ℝ)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hP0 : P∈nativeClosedUpperBall P (4*R) :=
    ⟨by change 0≤P (PDE.Common.lastIndex (n := m+1)); have hh : P (PDE.Common.lastIndex (n := m+1))=0 := hP; rw [hh],
      mem_ball_self (by positivity)⟩
  have hBound (x : E) (hx : x∈nativeClosedUpperBall P (4*R)) : ‖f x‖≤B := by
    have hh : ‖f x-f P‖≤(K : ℝ)*dist x P^(γ : ℝ) := by
      simpa only [dist_eq_norm] using hHolder.dist_le hx hP0
    have hd : dist x P≤4*R := (mem_ball.mp hx.2).le
    calc
      _ = ‖(f x-f P)+f P‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x-f P‖+‖f P‖ := norm_add_le _ _
      _ ≤ (K : ℝ)*(4*R)^(γ : ℝ)+‖f P‖ :=
        add_le_add (hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hd γ.coe_nonneg) K.coe_nonneg)) le_rfl
      _ = B := by dsimp only [B]; ring
  apply actualCoordinatePrimitive_holderOn
    (PDE.Common.lastIndex (n := m+1)) f hf
    (nativeClosedUpperBall P R) (nativeClosedUpperBall P (4*R)) hγ
    hR.le hB (by linarith only [hR])
  · intro x hx
    simpa only [Real.norm_eq_abs] using
      (native_height_abs_le_dist_to_boundary x P hP).trans (mem_ball.mp hx.2).le
  · intro x hx y hy
    exact (native_flat_patch_diameter P x y hx.2 hy.2).trans (by linarith)
  · intro x hx s hs
    refine ⟨?_,?_⟩
    · change 0≤actualCoordinateScale (PDE.Common.lastIndex (n := m+1)) s x
        (PDE.Common.lastIndex (n := m+1))
      rw [actualCoordinateScale_selected]
      exact mul_nonneg hs.1 hx.1
    · have hh := actualCoordinateScale_dist_le (PDE.Common.lastIndex (n := m+1)) hs x P
      rw [actualCoordinateScale_fix_zero_coordinate (PDE.Common.lastIndex (n := m+1))
        s P hP] at hh
      have hd : dist x P<R := hx.2
      change dist (actualCoordinateScale (PDE.Common.lastIndex (n := m+1)) s x) P<4*R
      linarith only [hh,hd,hR]
  · exact hHolder
  · exact hBound

end WeightedCalderon.CriticalRegularity
