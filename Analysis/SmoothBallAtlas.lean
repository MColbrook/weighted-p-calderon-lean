module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.RegularLevel
public import PDE.Elliptic.Regularity.Boundary.GeometricAtlas

/-! Genuine smooth ball graph boundary and actual C2 operational atlas.
Reuse/adaptation: PDEAtlas Team Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258, BallGeometry.hasContDiffGraphBoundary_ball.
The defining function R^2-norm(x-z)^2 is actually C-infinity; the SAME regular
level proof works at infinity instead of order1. Only those order annotations
and the corresponding one<=infinity proof change. No geometric atlas certificate.
AI adaptation Codex AI; all original attribution retained. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Metric SobolevSpace SobolevSpace.Boundary
open scoped InnerProductSpace ContDiff
variable {n : ℕ} [Fact (0 < n)]

theorem nativeBallSmoothGraphBoundary (z : ℝ^n) {R : ℝ} (hR : 0 < R) :
    HasContDiffGraphBoundary (⊤ : ℕ∞) (ball z R) := by
  let f : ℝ^n → ℝ := fun x ↦ R ^ 2 - ‖x - z‖ ^ 2
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  apply hasContDiffGraphBoundary_of_regular_level
    (f := f) (c := 0) hf.contDiffOn isOpen_univ (by simp)
  · intro x hx
    have hxR : ‖x - z‖ = R := by
      simpa only [frontier_ball z hR.ne', mem_sphere, dist_eq_norm] using hx
    exact ⟨mem_univ x, by simp only [f, hxR, sub_self]⟩
  · intro x hx hzero
    have hxR : ‖x - z‖ = R := by
      simpa only [frontier_ball z hR.ne', mem_sphere, dist_eq_norm] using hx
    have hd := (hasFDerivAt_const (R ^ 2) x).sub
      ((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const z))
    have he := congrArg (fun L : ℝ^n →L[ℝ] ℝ ↦ L (x - z)) (hd.fderiv.symm.trans hzero)
    simp only [sub_apply, zero_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, two_smul,
      real_inner_self_eq_norm_sq, hxR] at he
    nlinarith [sq_pos_of_pos hR]
  · intro x _
    rw [mem_ball_iff_norm]
    dsimp only [f]
    constructor <;> intro hx <;> nlinarith [norm_nonneg (x - z)]

def nativeBallC2Atlas (z : ℝ^n) {R : ℝ} (hR : 0 < R) : C2BoundaryAtlas n (ball z R) :=
  (nativeBallSmoothGraphBoundary z hR).c2BoundaryAtlas (by simp) isOpen_ball isBounded_ball

end WeightedCalderon.DistributionRegularity
end
