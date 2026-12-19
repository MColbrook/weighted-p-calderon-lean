module
public import NativeFlatBoundaryHeightGeometry
import Mathlib.Tactic

/-! Actual compact flat-face centres and the small physical halfball used in
the original linear boundary regularity theorem. Compactness, projected feet,
height bounds, interior room and diameter are derived from Euclidean geometry.
Reuse: Mathlib proper Euclidean balls and pinned PDEAtlas true boundary
hyperplane; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeFlatBoundaryPatch {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := HalfSpace.boundary n ∩ closedBall P R

theorem nativeFlatBoundaryPatch_isCompact {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsCompact (nativeFlatBoundaryPatch P R) := by
  have hFace : IsClosed (HalfSpace.boundary n) := by
    rw [←HalfSpace.frontier_upper]
    exact isClosed_frontier
  exact (isCompact_closedBall P R).of_isClosed_subset
    (hFace.inter isClosed_closedBall) inter_subset_right

theorem native_flat_patch_height_le_radius
    {n : ℕ} [Fact (0 < n)]
    (P x : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {r : ℝ} (hx : x ∈ ball P r) :
    x (PDE.Common.lastIndex (n := n)) ≤ r := by
  exact ((le_abs_self _).trans (native_height_abs_le_dist_to_boundary x P hP)).trans hx.le

theorem native_flat_patch_feet_subset
    {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {r R : ℝ} (hrR : 2*r ≤ R) :
    nativeFlatBoundaryFoot '' (HalfSpace.upper n ∩ ball P r) ⊆
      nativeFlatBoundaryPatch P R := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨nativeFlatBoundaryFoot_mem_boundary x,?_⟩
  have ht : 0 < x (PDE.Common.lastIndex (n := n)) := hx.1
  have hd : dist x P < r := hx.2
  have hh := native_height_abs_le_dist_to_boundary x P hP
  rw [abs_of_pos ht] at hh
  have hg := dist_triangle (nativeFlatBoundaryFoot x) x P
  rw [dist_comm (nativeFlatBoundaryFoot x) x,dist_nativeFlatBoundaryFoot,abs_of_pos ht] at hg
  change dist (nativeFlatBoundaryFoot x) P ≤ R
  linarith only [hg,hh,hd,hrR]

theorem native_flat_patch_interior_half_height_room
    {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {r R : ℝ} (hR : 0 < R) (hrR : 4*r ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ HalfSpace.upper n ∩ ball P r) :
    ball x (x (PDE.Common.lastIndex (n := n))/2) ⊆
      HalfSpace.upper n ∩ ball P R := by
  have ht : 0 < x (PDE.Common.lastIndex (n := n)) := hx.1
  have hUpper := native_ball_subset_upper_of_radius_le_height x
    (by linarith only [ht] : x (PDE.Common.lastIndex (n := n))/2 ≤ x (PDE.Common.lastIndex (n := n)))
  intro y hy
  refine ⟨hUpper hy,?_⟩
  have hHeight := native_flat_patch_height_le_radius P x hP hx.2
  have hdx : dist x P < r := hx.2
  have hdy : dist y x < x (PDE.Common.lastIndex (n := n))/2 := hy
  have hTri := dist_triangle y x P
  change dist y P < R
  linarith only [hTri,hdy,hdx,hHeight,hrR,hR]

theorem native_flat_patch_diameter
    {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (x y : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball P r) (hy : y ∈ ball P r) :
    dist x y ≤ 2*r := by
  have hh := dist_triangle x P y
  have hx' : dist x P < r := hx
  have hy' : dist y P < r := hy
  rw [dist_comm P y] at hh
  linarith only [hh,hx',hy']

end WeightedCalderon.CriticalRegularity
