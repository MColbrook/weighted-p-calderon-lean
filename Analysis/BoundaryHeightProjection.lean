module

public import ChartBoundaryGeometry
public import SmoothPhysicalBoundaryCharts
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual inverse-chart projection and physical boundary distance

A genuine smooth inverse flattening chart constructs a flat neighborhood
and one Lipschitz distance budget.  Projecting onto the actual flat face
produces a physical frontier point and bounds physical distance by the
true inward chart height.  All target membership and physical-radius
conditions are derived; no projection or geometry certificate is supplied.
Author: Codex AI.  Reuse: pinned Mathlib's local
Lipschitz theorem for C1 maps and the attributed actual inverse-face lemma.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Filter Metric
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

 def boundaryHeightProjection {n : ℕ} (i : Fin n) (y : Space n) : Space n :=
  y-EuclideanSpace.single i (y i)

 theorem boundaryHeightProjection_coordinate {n : ℕ} (i : Fin n) (y : Space n) :
    boundaryHeightProjection i y i=0 := by
  simp [boundaryHeightProjection]

 theorem dist_boundaryHeightProjection {n : ℕ} (i : Fin n) (y : Space n) :
    dist y (boundaryHeightProjection i y)=|y i| := by
  simp [boundaryHeightProjection,dist_eq_norm,PiLp.norm_single]

 theorem dist_boundaryHeightProjection_base_le {n : ℕ} (i : Fin n)
    (y z : Space n) (hz : z i=0) :
    dist (boundaryHeightProjection i y) z ≤ 2*dist y z := by
  have hcoord : |y i|≤dist y z := by
    simpa only [dist_eq_norm,PiLp.sub_apply,hz,sub_zero,Real.norm_eq_abs]
      using PiLp.norm_apply_le (y-z) i
  calc
    dist (boundaryHeightProjection i y) z ≤
        dist (boundaryHeightProjection i y) y+dist y z := dist_triangle _ _ _
    _=|y i|+dist y z := by rw [dist_comm,dist_boundaryHeightProjection]
    _≤2*dist y z := by linarith

 theorem exists_actual_inverse_chart_boundary_projection_bound {n : ℕ} [NeZero n]
    (Ω : Set (Space n)) (e : OpenPartialHomeomorph (Space n) (Space n))
    (i : Fin n) (P : Space n) (hP : P ∈ e.source)
    (hei : ContDiff ℝ ∞ e.symm)
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i) (hface : e P i=0)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ K : ℝ,0 < δ ∧ 0 < K ∧ ∀ y ∈ ball (e P) δ,
      y ∈ e.target ∧ boundaryHeightProjection i y ∈ e.target ∧
      e.symm (boundaryHeightProjection i y) ∈ frontier Ω ∩ ball P r ∧
      e.symm y ∈ ball P r ∧
      dist (e.symm y) (e.symm (boundaryHeightProjection i y)) < r ∧
      dist (e.symm y) (e.symm (boundaryHeightProjection i y)) ≤ K*|y i| := by
  have hi1 : ContDiff ℝ 1 e.symm := hei.of_le (by simp)
  obtain ⟨K,t,ht,hLip⟩ := hi1.contDiffAt.exists_lipschitzOnWith (x := e P)
  have heP : e P ∈ e.target := e.map_source hP
  have hcont : Tendsto e.symm (𝓝 (e P)) (𝓝 P) := by
    have hh := hei.continuous.continuousAt (x := e P)
    change Tendsto e.symm (𝓝 (e P)) (𝓝 (e.symm (e P))) at hh
    rwa [e.left_inv hP] at hh
  have hpre : e.symm ⁻¹' ball P (r/2) ∈ 𝓝 (e P) :=
    hcont (ball_mem_nhds P (half_pos hr))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds heP) (inter_mem ht hpre))
  refine ⟨d/4,(K : ℝ)+1,by positivity,by positivity,?_⟩
  intro y hy
  have hyδ : dist y (e P) < d/4 := hy
  have hyD : y ∈ ball (e P) d := by
    change dist y (e P) < d
    linarith
  have hπD : boundaryHeightProjection i y ∈ ball (e P) d := by
    change dist (boundaryHeightProjection i y) (e P) < d
    exact lt_of_le_of_lt (dist_boundaryHeightProjection_base_le i y (e P) hface)
      (by linarith)
  have hydata := hball hyD
  have hπdata := hball hπD
  have hQfront : e.symm (boundaryHeightProjection i y) ∈ frontier Ω :=
    ConductivityMetric.inverse_chart_face_mem_frontier Ω e i hside _
      ⟨hπdata.1,boundaryHeightProjection_coordinate i y⟩
  have hyphys : e.symm y ∈ ball P (r/2) := hydata.2.2
  have hQphys : e.symm (boundaryHeightProjection i y) ∈ ball P (r/2) := hπdata.2.2
  have hdist : dist (e.symm y) (e.symm (boundaryHeightProjection i y)) < r := by
    have hb := dist_triangle (e.symm y) P (e.symm (boundaryHeightProjection i y))
    have h1 : dist (e.symm y) P < r/2 := hyphys
    have h2 : dist P (e.symm (boundaryHeightProjection i y)) < r/2 := by
      have hh : dist (e.symm (boundaryHeightProjection i y)) P < r/2 := hQphys
      rwa [dist_comm] at hh
    linarith
  have hquant : dist (e.symm y) (e.symm (boundaryHeightProjection i y)) ≤
      ((K : ℝ)+1)*|y i| := by
    have hh := hLip.dist_le_mul y hydata.2.1 (boundaryHeightProjection i y) hπdata.2.1
    rw [dist_boundaryHeightProjection] at hh
    exact hh.trans (by nlinarith [abs_nonneg (y i)])
  exact ⟨hydata.1,hπdata.1,⟨hQfront,ball_subset_ball (by linarith) hQphys⟩,
    ball_subset_ball (by linarith) hyphys,hdist,hquant⟩

end WeightedCalderon.CriticalRegularity
