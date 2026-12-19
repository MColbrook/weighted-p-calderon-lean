module
public import SmoothPhysicalAtlas
public import SecondOrderBallCutoffs
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry
import Mathlib.Tactic
/-! Actual boundary chart rooms and nested smooth cutoffs.
The original smooth domain supplies the atlas. In any actual source chart,
the selected boundary point is on the true flat face. Genuine ball cutoffs
and a positive target room are constructed, and the inverse maps the closed
upper side into the original closure. No side or cutoff certificate is supplied.
Attributed PDEAtlas IsImage boundary/closure calculus and actual ball cutoffs
are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric Filter TopologicalSpace SobolevSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

theorem actual_boundary_chart_inverse_maps_closed_upper_to_closure
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    {y : EuclideanSpace ℝ (Fin n)} (hyt : y∈(A.chart a).target)
    (hy : y∈closure (HalfSpace.upper n)) :
    (A.chart a).symm y∈closure Ω := by
  letI : Boundary.C1ExtensionAtlas n Ω := A
  have hImage := (Trace.C1.chart_isImage_domain (n := n) (Ω := Ω) a).closure
  apply (hImage.apply_mem_iff ((A.chart a).map_target hyt)).mp
  simpa only [(A.chart a).right_inv hyt] using hy

theorem exists_actual_boundary_chart_nested_flat_cutoffs
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P∈frontier Ω)
    (hPs : P∈(A.chart a).source) :
    ∃ (R : ℝ)
      (χ ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤),
      0<R ∧ A.chart a P∈HalfSpace.boundary n ∧
      closedBall (A.chart a P) (16*R)⊆(A.chart a).target ∧
      tsupport χ.toFun⊆ball (A.chart a P) (8*R) ∧
      (∀ y∈closedBall (A.chart a P) (4*R),χ.toFun y=1) ∧
      tsupport ξ.toFun⊆ball (A.chart a P) (16*R) ∧
      (∀ y∈closedBall (A.chart a P) (12*R),ξ.toFun y=1) ∧
      (∀ y∈tsupport χ.toFun,ξ.toFun =ᶠ[nhds y] 1) ∧
      (∀ y,0≤χ.toFun y ∧ χ.toFun y≤1) ∧
      (∀ y,0≤ξ.toFun y ∧ ξ.toFun y≤1) := by
  letI : Boundary.C1ExtensionAtlas n Ω := A
  have hPt : A.chart a P∈(A.chart a).target := (A.chart a).map_source hPs
  obtain ⟨ρ,hρ,hRoom⟩ := Metric.isOpen_iff.mp (A.chart a).open_target
    (A.chart a P) hPt
  let R : ℝ := ρ/32
  have hR : 0<R := by dsimp only [R]; positivity
  have hTarget : closedBall (A.chart a P) (16*R)⊆(A.chart a).target := by
    apply (closedBall_subset_ball (show 16*R<ρ by dsimp only [R]; linarith)).trans
    exact hRoom
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ :=
    exists_ball_cutoffs_with_first_second_coordinate_bounds (n := n)
  obtain ⟨χ,hχSupp,hχOne,hχRange,hχFirst,hχSecond⟩ :=
    hCut (A.chart a P) (4*R) (8*R) (by positivity) (by linarith)
  obtain ⟨ξ,hξSupp,hξOne,hξRange,hξFirst,hξSecond⟩ :=
    hCut (A.chart a P) (12*R) (16*R) (by positivity) (by linarith)
  refine ⟨R,χ,ξ,hR,(Trace.C1.chart_mem_boundary_iff a hPs).mpr hP,
    hTarget,hχSupp,hχOne,hξSupp,hξOne,?_,hχRange,hξRange⟩
  intro y hy
  have hyCore : y∈ball (A.chart a P) (12*R) :=
    (ball_subset_ball (by linarith : 8*R≤12*R)) (hχSupp hy)
  filter_upwards [isOpen_ball.mem_nhds hyCore] with z hz
  exact hξOne z (ball_subset_closedBall hz)

end WeightedCalderon.CriticalRegularity
