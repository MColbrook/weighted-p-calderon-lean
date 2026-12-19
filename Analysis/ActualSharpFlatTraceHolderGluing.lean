module
public import NativeFlatBoundaryHeightGeometry
public import HolderDerivativeComposition
import Mathlib.Tactic
/-! No-loss Holder gluing toward a flat boundary.
Uniform local Holder bounds, actual pointwise approach to one Holder trace,
and genuine native foot/height geometry give the SAME exponent on any upper
set. Near pairs use the actual local ball; far pairs use two foot approaches.
No PDE, interpolation exponent or normalized height-blowup estimate is assumed.
Codex AI; attributed Mathlib/project metric geometry
and the actual Holder norm-characterization are reused unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_same_exponent_flat_holder_of_point_trace
    {n : ℕ} [Fact (0<n)] (a Ci Cp Ct : ℝ≥0)
    {κ : ℝ} (hκ : 0<κ) :
    ∃ C : ℝ≥0,
      ∀ (G c : EuclideanSpace ℝ (Fin n)→ℝ)
        (S : Set (EuclideanSpace ℝ (Fin n))),S⊆HalfSpace.upper n →
      (∀ x∈S,HolderOnWith Ci a G
        (ball x (κ*x (PDE.Common.lastIndex (n := n))))) →
      (∀ x∈S,‖G x-c (nativeFlatBoundaryFoot x)‖≤
        (Cp : ℝ)*(x (PDE.Common.lastIndex (n := n)))^(a : ℝ)) →
      HolderOnWith Ct a c (nativeFlatBoundaryFoot '' S) →
      HolderOnWith C a G S := by
  let A : ℝ := 1+1/κ
  let B : ℝ := 3+2/κ
  have hA : 0<A := by dsimp only [A]; positivity
  have hB : 0<B := by dsimp only [B]; positivity
  let C0 : ℝ := (Ci : ℝ)+2*(Cp : ℝ)*A^(a : ℝ)+(Ct : ℝ)*B^(a : ℝ)
  have hC0 : 0≤C0 := by dsimp only [C0]; positivity
  let C : ℝ≥0 := Real.toNNReal C0
  refine ⟨C,?_⟩
  intro G c S hS hLocal hPoint hTrace
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  let tx := x (PDE.Common.lastIndex (n := n))
  let ty := y (PDE.Common.lastIndex (n := n))
  let d := dist x y
  have htx : 0<tx := hS hx
  have hty : 0<ty := hS hy
  have hd : 0≤d := dist_nonneg
  have hC : (C : ℝ)=C0 := Real.coe_toNNReal _ hC0
  rw [hC]
  by_cases hNear : d<κ*tx
  · have hxBall : x∈ball x (κ*tx) := mem_ball_self (mul_pos hκ htx)
    have hyBall : y∈ball x (κ*tx) := by
      rw [mem_ball,dist_comm]
      exact hNear
    have hh := (hLocal x hx).dist_le hxBall hyBall
    have hNorm : ‖G x-G y‖≤(Ci : ℝ)*d^(a : ℝ) := by
      simpa only [d,dist_eq_norm] using hh
    exact hNorm.trans (mul_le_mul_of_nonneg_right
      (by
        have hRest : 0≤2*(Cp : ℝ)*A^(a : ℝ)+(Ct : ℝ)*B^(a : ℝ) := by positivity
        dsimp only [C0]
        linarith only [hRest]) (Real.rpow_nonneg hd _))
  · have hxSmall : tx≤d/κ := by
      apply (le_div_iff₀ hκ).mpr
      simpa only [mul_comm] using le_of_not_gt hNear
    have hySmall : ty≤tx+d := by
      have hh := (le_abs_self
        (y (PDE.Common.lastIndex (n := n))-x (PDE.Common.lastIndex (n := n)))).trans
          (native_height_sub_le_dist y x)
      rw [dist_comm] at hh
      change ty-tx≤d at hh
      linarith only [hh]
    have hxA : tx≤A*d := by
      have he : A*d=d/κ+d := by dsimp only [A]; ring
      rw [he]
      exact hxSmall.trans (le_add_of_nonneg_right hd)
    have hyA : ty≤A*d := by
      have he : A*d=d/κ+d := by dsimp only [A]; ring
      rw [he]
      linarith only [hySmall,hxSmall]
    have hFoot : dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y)≤B*d := by
      have hh := nativeFlatBoundaryFoot_dist_le_triangle x y
      rw [abs_of_pos htx,abs_of_pos hty] at hh
      have he : B*d=3*d+2*(d/κ) := by dsimp only [B]; ring
      rw [he]
      change dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y)≤
        3*d+2*(d/κ)
      change dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y)≤tx+d+ty at hh
      linarith only [hh,hxSmall,hySmall,hd]
    have hPower (t : ℝ) (ht : 0≤t) (htA : t≤A*d) :
        t^(a : ℝ)≤A^(a : ℝ)*d^(a : ℝ) := by
      have hh := Real.rpow_le_rpow ht htA a.coe_nonneg
      rw [Real.mul_rpow hA.le hd] at hh
      exact hh
    have hxPoint : ‖G x-c (nativeFlatBoundaryFoot x)‖≤
        (Cp : ℝ)*A^(a : ℝ)*d^(a : ℝ) :=
      (hPoint x hx).trans ((mul_le_mul_of_nonneg_left
        (hPower tx htx.le hxA) Cp.coe_nonneg).trans_eq (by ring))
    have hyPoint : ‖G y-c (nativeFlatBoundaryFoot y)‖≤
        (Cp : ℝ)*A^(a : ℝ)*d^(a : ℝ) :=
      (hPoint y hy).trans ((mul_le_mul_of_nonneg_left
        (hPower ty hty.le hyA) Cp.coe_nonneg).trans_eq (by ring))
    have hTrace0 : ‖c (nativeFlatBoundaryFoot x)-c (nativeFlatBoundaryFoot y)‖≤
        (Ct : ℝ)*dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y)^(a : ℝ) := by
      simpa only [dist_eq_norm] using
        hTrace.dist_le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have hTrace1 : ‖c (nativeFlatBoundaryFoot x)-c (nativeFlatBoundaryFoot y)‖≤
        (Ct : ℝ)*B^(a : ℝ)*d^(a : ℝ) := by
      have hh := hTrace0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hFoot a.coe_nonneg) Ct.coe_nonneg)
      rw [Real.mul_rpow hB.le hd] at hh
      exact hh.trans_eq (by ring)
    have hTri := dist_triangle4 (G x) (c (nativeFlatBoundaryFoot x))
      (c (nativeFlatBoundaryFoot y)) (G y)
    simp only [dist_eq_norm] at hTri
    rw [norm_sub_rev (c (nativeFlatBoundaryFoot y)) (G y)] at hTri
    have hBound : ‖G x-G y‖≤
        (2*(Cp : ℝ)*A^(a : ℝ)+(Ct : ℝ)*B^(a : ℝ))*d^(a : ℝ) := by
      nlinarith only [hTri,hxPoint,hyPoint,hTrace1]
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C0]; linarith only [Ci.coe_nonneg])
      (Real.rpow_nonneg hd _))

end WeightedCalderon.CriticalRegularity
