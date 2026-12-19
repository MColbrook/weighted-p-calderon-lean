module
public import NativeOddGradientBoundaryAverages
import Mathlib.Tactic

/-! Literal Euclidean flat-boundary foot and height/ball geometry. Coordinate
norm control and true sparse-vector norms prove all containments; no geometric
or norm certificate is assumed. Pinned Mathlib/PDEAtlas geometry reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
open scoped Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [Fact (0 < n)]

def nativeFlatBoundaryFoot (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x-EuclideanSpace.single (PDE.Common.lastIndex (n := n))
    (x (PDE.Common.lastIndex (n := n)))

theorem nativeFlatBoundaryFoot_mem_boundary (x : EuclideanSpace ℝ (Fin n)) :
    nativeFlatBoundaryFoot x ∈ HalfSpace.boundary n := by
  change (nativeFlatBoundaryFoot x) (PDE.Common.lastIndex (n := n))=0
  simp [nativeFlatBoundaryFoot]

theorem dist_nativeFlatBoundaryFoot (x : EuclideanSpace ℝ (Fin n)) :
    dist x (nativeFlatBoundaryFoot x)=|x (PDE.Common.lastIndex (n := n))| := by
  simp only [dist_eq_norm,nativeFlatBoundaryFoot,sub_sub_cancel,PiLp.norm_single,
    Real.norm_eq_abs]

theorem native_height_sub_le_dist (x y : EuclideanSpace ℝ (Fin n)) :
    |x (PDE.Common.lastIndex (n := n))-y (PDE.Common.lastIndex (n := n))| ≤
      dist x y := by
  have hh := PiLp.norm_apply_le (x-y) (PDE.Common.lastIndex (n := n))
  simpa only [PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using hh

theorem native_height_abs_le_dist_to_boundary
    (x P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) :
    |x (PDE.Common.lastIndex (n := n))| ≤ dist x P := by
  have hP0 : P (PDE.Common.lastIndex (n := n))=0 := hP
  simpa only [hP0,sub_zero] using native_height_sub_le_dist x P

theorem native_ball_subset_upper_of_radius_le_height
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : r ≤ x (PDE.Common.lastIndex (n := n))) :
    ball x r ⊆ HalfSpace.upper n := by
  intro y hy
  have hh := (le_abs_self
    (x (PDE.Common.lastIndex (n := n))-y (PDE.Common.lastIndex (n := n)))).trans
      (native_height_sub_le_dist x y)
  have hd : dist x y < r := by simpa only [dist_comm] using mem_ball.mp hy
  change 0 < y (PDE.Common.lastIndex (n := n))
  linarith only [hh,hd,hr]

theorem native_ball_subset_boundary_double_height
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ HalfSpace.upper n) {r : ℝ}
    (hr : r ≤ x (PDE.Common.lastIndex (n := n))) :
    ball x r ⊆ ball (nativeFlatBoundaryFoot x)
      (2*x (PDE.Common.lastIndex (n := n))) := by
  have hHeight : 0 < x (PDE.Common.lastIndex (n := n)) := hx
  have hDist : dist x (nativeFlatBoundaryFoot x)=
      x (PDE.Common.lastIndex (n := n)) := by
    rw [dist_nativeFlatBoundaryFoot,abs_of_pos hHeight]
  intro y hy
  apply (dist_triangle y x (nativeFlatBoundaryFoot x)).trans_lt
  rw [hDist]
  have hd : dist y x < r := hy
  linarith only [hd,hr]

theorem nativeFlatBoundaryFoot_dist_le_triangle
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (nativeFlatBoundaryFoot x) (nativeFlatBoundaryFoot y) ≤
      |x (PDE.Common.lastIndex (n := n))|+dist x y+
        |y (PDE.Common.lastIndex (n := n))| := by
  have hh := dist_triangle4 (nativeFlatBoundaryFoot x) x y (nativeFlatBoundaryFoot y)
  rw [dist_comm (nativeFlatBoundaryFoot x) x,dist_nativeFlatBoundaryFoot,
    dist_nativeFlatBoundaryFoot] at hh
  exact hh

end WeightedCalderon.CriticalRegularity
