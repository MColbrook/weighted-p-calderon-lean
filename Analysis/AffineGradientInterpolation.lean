module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! Actual affine-value to gradient interpolation on a true interior ball.
Codex AI. Reuses the pinned Apache-2.0 Mathlib convex mean-value
inequality, Holder estimates and operator norm proof. No PDE regularity,
unknown gradient floor, boundary representative or numerical oracle is assumed.
This is a quantitative auxiliary step towards the original boundary argument. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem holder_taylor_remainder_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x y : E) (r R : ℝ) (H a : ℝ≥0)
    (hr : 0<r) (hrR : r<R)
    (hDiff : ∀ z∈ball x R,DifferentiableAt ℝ u z)
    (hHolder : HolderOnWith H a (fderiv ℝ u) (ball x R))
    (hy : y∈closedBall x r) :
    ‖u y-u x-fderiv ℝ u x (y - x)‖≤(H : ℝ)*r^(a : ℝ)*‖y - x‖ := by
  have hSub : closedBall x r⊆ball x R := fun z hz =>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hrR)
  have hx : x∈closedBall x r := mem_closedBall_self hr.le
  have hBound : ∀ z∈closedBall x r,
      ‖fderiv ℝ u z-fderiv ℝ u x‖≤(H : ℝ)*r^(a : ℝ) := by
    intro z hz
    simpa only [dist_eq_norm] using
      hHolder.dist_le_of_le (hSub hz) (hSub hx) (mem_closedBall.mp hz)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hDiff z (hSub hz)) hBound (convex_closedBall x r) hx hy

theorem norm_affine_gradient_sub_le_of_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (φ : E →L[ℝ] ℝ) (c : ℝ) (x : E)
    (r R Evalue : ℝ) (H a : ℝ≥0)
    (hr : 0<r) (hrR : r<R) (hE : 0≤Evalue)
    (hDiff : ∀ z∈ball x R,DifferentiableAt ℝ u z)
    (hHolder : HolderOnWith H a (fderiv ℝ u) (ball x R))
    (hValue : ∀ z∈ball x R,‖u z - c - φ (z - x)‖≤Evalue) :
    ‖fderiv ℝ u x - φ‖≤2*Evalue/r+(H : ℝ)*r^(a : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x+r • v
  have hyNorm : ‖y - x‖=r := by
    simp only [y,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  have hy : y∈closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,hyNorm]
  have hSub : closedBall x r⊆ball x R := fun z hz =>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hrR)
  have hx : x∈closedBall x r := mem_closedBall_self hr.le
  have hTaylor := holder_taylor_remainder_on_ball u x y r R H a hr hrR hDiff hHolder hy
  have hValueDiff : ‖u y-u x - φ (y - x)‖≤2*Evalue := by
    have heq : u y-u x - φ (y - x)=
        (u y - c - φ (y - x))-(u x - c - φ (x - x)) := by
      simp only [sub_self,map_zero]
      ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by
      linarith only [hValue y (hSub hy),hValue x (hSub hx)])
  have hLinear : (fderiv ℝ u x - φ) (y - x)=
      (u y-u x - φ (y - x))-(u y-u x-fderiv ℝ u x (y - x)) := by
    simp only [ContinuousLinearMap.sub_apply]
    ring
  have hScale : ‖(fderiv ℝ u x - φ) (y - x)‖=r*‖(fderiv ℝ u x - φ) v‖ := by
    simp only [y,add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hWeighted : r*‖(fderiv ℝ u x - φ) v‖≤
      2*Evalue+(H : ℝ)*r^(a : ℝ)*r := by
    rw [←hScale,hLinear]
    apply (norm_sub_le _ _).trans
    exact add_le_add hValueDiff (by simpa only [hyNorm] using hTaylor)
  calc
    _ ≤ (2*Evalue+(H : ℝ)*r^(a : ℝ)*r)/r :=
      (le_div_iff₀ hr).mpr (by nlinarith only [hWeighted])
    _ = _ := by field_simp <;> ring

end WeightedCalderon.CriticalRegularity
