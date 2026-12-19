module
public import NativeFlatBoundaryHeightGeometry
public import HolderDerivativeComposition
import Mathlib.Tactic

/-! Actual flat-boundary geometry converts pointwise approach to the SAME trace
and Holder continuity of that trace into the boundary range oscillation used
in the height interpolation. All points are physical; no boundary limiting
value or oscillation estimate is assumed independently. Mathlib and project
geometry reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_flat_trace_approach_oscillation
    {n : ℕ} [Fact (0 < n)]
    (G c : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (a b Ct : ℝ≥0) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hS : S ⊆ HalfSpace.upper n)
    (hHeight : ∀ x ∈ S,x (PDE.Common.lastIndex (n := n)) ≤ 1/4)
    (hDiam : ∀ x ∈ S,∀ y ∈ S,dist x y ≤ 1/4)
    (hPoint : ∀ x ∈ S,‖G x-c (nativeFlatBoundaryFoot x)‖ ≤
      Cp*(x (PDE.Common.lastIndex (n := n)))^(b : ℝ))
    (hTrace : HolderOnWith Ct a c (nativeFlatBoundaryFoot '' S)) :
    ∀ x ∈ S,∀ y ∈ S,‖G x-G y‖ ≤
      (2*Cp+(Ct : ℝ)*(3:ℝ)^(a : ℝ))*
        (x (PDE.Common.lastIndex (n := n))+dist x y)^((min a b : ℝ≥0) : ℝ) := by
  intro x hx y hy
  let tx := x (PDE.Common.lastIndex (n := n))
  let ty := y (PDE.Common.lastIndex (n := n))
  let d := dist x y
  let s := tx+d
  have htx : 0 < tx := hS hx
  have hty : 0 < ty := hS hy
  have hs : 0 < s := add_pos_of_pos_of_nonneg htx dist_nonneg
  have hs1 : s ≤ 1 := by
    have h1 := hHeight x hx
    have h2 := hDiam x hx y hy
    dsimp only [s,tx,d]
    linarith only [h1,h2]
  have htyS : ty ≤ s := by
    have hh := native_height_sub_le_dist y x
    have hh' : ty-tx ≤ dist y x := (le_abs_self _).trans hh
    rw [dist_comm] at hh'
    dsimp only [s,d]
    linarith only [hh']
  have hPower (z : ℝ) (hz : 0 ≤ z) (hzs : z ≤ s) :
      z^(b : ℝ) ≤ s^((min a b : ℝ≥0) : ℝ) :=
    (Real.rpow_le_rpow hz hzs b.coe_nonneg).trans
      (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by exact_mod_cast min_le_right a b))
  have hxPower := hPower tx htx.le (by dsimp only [s]; exact le_add_of_nonneg_right dist_nonneg)
  have hyPower := hPower ty hty.le htyS
  have hFoot : dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y) ≤ 3*s := by
    have hh := nativeFlatBoundaryFoot_dist_le_triangle x y
    rw [abs_of_pos htx,abs_of_pos hty] at hh
    change dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y) ≤ 3*s
    dsimp only [tx,ty,d] at htyS
    dsimp only [s,tx,d] at *
    linarith only [hh,htyS,hs]
  have ht0 : ‖c (nativeFlatBoundaryFoot x)-c (nativeFlatBoundaryFoot y)‖ ≤
      (Ct : ℝ)*dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y)^(a : ℝ) := by
    simpa only [dist_eq_norm] using
      hTrace.dist_le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have ht1 : ‖c (nativeFlatBoundaryFoot x)-c (nativeFlatBoundaryFoot y)‖ ≤
      (Ct : ℝ)*(3:ℝ)^(a : ℝ)*s^((min a b : ℝ≥0) : ℝ) := by
    calc
      _ ≤ (Ct : ℝ)*(3*s)^(a : ℝ) :=
        ht0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hFoot a.coe_nonneg) Ct.coe_nonneg)
      _ = ((Ct : ℝ)*(3:ℝ)^(a : ℝ))*s^(a : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hs.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by exact_mod_cast min_le_left a b))
        (mul_nonneg Ct.coe_nonneg (Real.rpow_nonneg (by norm_num) _))
  have hx1 := (hPoint x hx).trans (mul_le_mul_of_nonneg_left hxPower hCp)
  have hy1 := (hPoint y hy).trans (mul_le_mul_of_nonneg_left hyPower hCp)
  have hTriangle : ‖G x-G y‖ ≤
      ‖G x-c (nativeFlatBoundaryFoot x)‖+
        ‖c (nativeFlatBoundaryFoot x)-c (nativeFlatBoundaryFoot y)‖+
          ‖G y-c (nativeFlatBoundaryFoot y)‖ := by
    calc
      _ ≤ ‖G x-c (nativeFlatBoundaryFoot x)‖+
          ‖c (nativeFlatBoundaryFoot x)-G y‖ := by simpa only [dist_eq_norm] using dist_triangle (G x) (c (nativeFlatBoundaryFoot x)) (G y)
      _ ≤ _ := by
        have hh := dist_triangle (c (nativeFlatBoundaryFoot x)) (c (nativeFlatBoundaryFoot y)) (G y)
        simp only [dist_eq_norm] at hh
        rw [norm_sub_rev (c (nativeFlatBoundaryFoot y)) (G y)] at hh
        linarith only [hh]
  nlinarith only [hTriangle,hx1,ht1,hy1]

end WeightedCalderon.CriticalRegularity
