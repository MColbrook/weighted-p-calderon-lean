module
public import HalfspaceZeroTraceVerticalValue
public import SecondOrderBallCutoffs
import Mathlib.Tactic

/-! Literal contained coordinate cylinders and cutoff-free vertical Sobolev values.
The dimensional constant precedes every state, centre and radius. The cutoff
and its core germ are CONSTRUCTED; the actual zero-trace/ACL result is reused.
Codex AI; Mathlib continuous-linear-map norm bounds. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Slices
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_coordinate_cylinder_ball_constant {m : ℕ} :
    ∃ B : ℝ,1≤B ∧
      ∀ (z y : EuclideanSpace ℝ (Fin m)) (r t : ℝ),0<r →
        dist y z<r/(4*B) → |t|≤r/(4*B) →
        dist (joinCoordinate (Fin.last m) (y,t))
          (joinCoordinate (Fin.last m) (z,0))<r := by
  let e := (coordinateContinuousLinearEquiv (Fin.last m)).symm.toContinuousLinearMap
  let B : ℝ := max ‖e‖ 1
  have hB : 1≤B := le_max_right _ _
  have hBpos : 0<B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B,hB,?_⟩
  intro z y r t hr hy ht
  have hy' : ‖y-z‖≤r/(4*B) := (dist_eq_norm y z ▸ hy).le
  have hp : ‖((y,t)-(z,0))‖≤r/(4*B) := by
    change max ‖y-z‖ ‖t-0‖≤r/(4*B)
    simpa only [sub_zero,Real.norm_eq_abs] using max_le hy' ht
  change dist (e (y,t)) (e (z,0))<r
  rw [dist_eq_norm,←map_sub]
  calc
    _ ≤ ‖e‖*‖((y,t)-(z,0))‖ := e.le_opNorm _
    _ ≤ B*(r/(4*B)) := mul_le_mul (le_max_left _ _) hp (norm_nonneg _)
      (le_trans (norm_nonneg _) (le_max_left _ _))
    _ = r/4 := by field_simp
    _ < r := by linarith

theorem exists_actual_halfspace_vertical_value_bound_on_ball {m : ℕ} :
    ∃ B : ℝ,1≤B ∧
      ∀ (W H : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      W∈wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r M : ℝ),0<r → 0≤M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈Metric.ball (joinCoordinate (Fin.last m) (z,0)) r →
        |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (W+H) x|≤M) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        dist (splitCoordinate (Fin.last m) x).1 z<r/(4*B) ∧
          0<x (Fin.last m) ∧ x (Fin.last m)≤r/(4*B) →
        |wkpBaseCoordinateCLM (W+H) x-
          f (joinCoordinate (Fin.last m) ((splitCoordinate (Fin.last m) x).1,0))|
            ≤M*x (Fin.last m) := by
  obtain ⟨B,hB,hGeom⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  refine ⟨B,hB,?_⟩
  intro W H hW f hf hfc hH z r M hr hM hcap
  let P := joinCoordinate (Fin.last m) (z,0)
  let ρ : ℝ := r/(4*B)
  have hBpos : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hρ : 0<ρ := div_pos hr (by positivity)
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ :=
    exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨ζ,hSupp,hOne,hBounds,hFirst,hSecond⟩ := hCut P r (2*r) hr (by linarith)
  have hCore : ∀ x∈Metric.ball P r,ζ.toFun =ᶠ[nhds x] 1 := by
    intro x hx
    filter_upwards [Metric.isOpen_ball.eventually_mem hx] with y hy
    exact hOne y (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le)
  have hCylinder : ∀ x : EuclideanSpace ℝ (Fin (m+1)),
      (splitCoordinate (Fin.last m) x).1∈Metric.ball z ρ ∧
        0<x (Fin.last m) ∧ x (Fin.last m)≤ρ → x∈Metric.ball P r := by
    intro x hx
    have ht : |x (Fin.last m)|≤r/(4*B) := by
      simpa only [abs_of_pos hx.2.1] using hx.2.2
    have hg := hGeom z (splitCoordinate (Fin.last m) x).1 r
      (x (Fin.last m)) hr hx.1 ht
    have he : joinCoordinate (Fin.last m)
        ((splitCoordinate (Fin.last m) x).1,x (Fin.last m))=x :=
      join_splitCoordinate (Fin.last m) x
    simpa only [he,P,Metric.mem_ball] using hg
  have hBoundary : ∀ y∈Metric.ball z ρ,joinCoordinate (Fin.last m) (y,0)∈Metric.ball P r := by
    intro y hy
    exact hGeom z y r 0 hr hy (by simpa using hρ.le)
  simpa only [Metric.mem_ball] using
    actual_halfspace_zero_trace_vertical_value_bound_on_cylinder W H hW f hf hfc hH ζ
      (Metric.ball P r) hCore (Metric.ball z ρ) Metric.isOpen_ball.measurableSet
      M ρ hM hρ hCylinder hBoundary hcap

end WeightedCalderon.CriticalRegularity
