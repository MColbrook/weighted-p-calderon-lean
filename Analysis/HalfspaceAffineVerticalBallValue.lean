module
public import HalfspaceZeroTraceAffineVerticalValue
public import HalfspaceVerticalBallValue

/-! Actual affine normal-value control on a genuinely contained boundary
cylinder. The dimensional containment constant and the smooth cutoff are
constructed, with the slope compared only inside finite ACL integrals.
Codex AI, reusing the attributed actual geometry. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Slices
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_halfspace_vertical_affine_value_bound_on_ball {m : ℕ} :
    ∃ B : ℝ,1≤B ∧
      ∀ (W H : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))),
      W∈wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r c M : ℝ),0<r → 0≤M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈Metric.ball (joinCoordinate (Fin.last m) (z,0)) r →
        |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (W+H) x-c|≤M) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        dist (splitCoordinate (Fin.last m) x).1 z<r/(4*B) ∧
          0<x (Fin.last m) ∧ x (Fin.last m)≤r/(4*B) →
        |wkpBaseCoordinateCLM (W+H) x-
          f (joinCoordinate (Fin.last m) ((splitCoordinate (Fin.last m) x).1,0))-c*x (Fin.last m)|
            ≤M*x (Fin.last m) := by
  obtain ⟨B,hB,hGeom⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  refine ⟨B,hB,?_⟩
  intro W H hW f hf hfc hH z r c M hr hM hcap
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
    actual_halfspace_zero_trace_vertical_affine_value_bound_on_cylinder W H hW f hf hfc hH ζ
      (Metric.ball P r) hCore (Metric.ball z ρ) Metric.isOpen_ball.measurableSet
      c M ρ hM hρ hCylinder hBoundary hcap

end WeightedCalderon.CriticalRegularity
