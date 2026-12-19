module
public import BoundaryJoinedRegular
public import TopologyContinuation
public import ActualWeightedBoundaryJoinedMetricRoom
/-! Actual exterior accessibility recovers the full interior metric matching
for EVERY already selected joined room. A preconnected exterior component
cannot meet an interior regular component without that component's closure
meeting the original frontier. No kernel/source is reselected.
Mathlib connected-component and closure arguments are reused with attribution.
New proof: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Accessibility
open Set
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem domain_inter_exteriorAccessible_subset_boundaryJoinedRegular
    {n : ℕ} (D : SmoothBoundedDomain n) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) :
    (D.carrier : Set (Space n)) ∩ exteriorAccessible D.carrier a ⊆
      boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space n))) := by
  rintro z ⟨hzD,x0,hx0,hzH⟩
  let U := (D.carrier : Set (Space n)) ∩ {y | a y ≠ 0}
  let C := connectedComponentIn U z
  let H := accessibleFrom D.carrier a x0
  have hzU : z ∈ U :=
    ⟨hzD,regularNeighborhood_nonzero_inside D.carrier a hzD
      (accessibleFrom_subset D.carrier a x0 hzH)⟩
  have hzC : z ∈ C := mem_connectedComponentIn hzU
  refine ⟨z,hzC,?_⟩
  by_contra hNo
  have hCD : C ⊆ (D.carrier : Set (Space n)) :=
    (connectedComponentIn_subset U z).trans inter_subset_left
  have hClosure : closure C ∩ H ⊆ C := by
    intro y hy
    have hyD : y ∈ (D.carrier : Set (Space n)) := by
      by_contra hyNot
      have hyClD : y ∈ closure (D.carrier : Set (Space n)) :=
        closure_mono hCD hy.1
      have hyFront : y ∈ frontier (D.carrier : Set (Space n)) := by
        rw [frontier,D.carrier.isOpen.interior_eq]
        exact ⟨hyClD,hyNot⟩
      exact hNo ⟨y,hyFront,hy.1⟩
    exact WeightedCalderon.Continuation.component_closure_inter_subset
      U z hzU ⟨hy.1,hyD,
        regularNeighborhood_nonzero_inside D.carrier a hyD
          (accessibleFrom_subset D.carrier a x0 hy.2)⟩
  have hHsub : H ⊆ C :=
    (accessibleFrom_isPreconnected D.carrier a x0).subset_of_closure_inter_subset
      (regularInterior_isOpen D a ha).connectedComponentIn ⟨z,hzH,hzC⟩ hClosure
  have hxH : x0 ∈ H :=
    mem_connectedComponentIn (mem_regularNeighborhood_of_exterior D.carrier a hx0)
  exact hx0 (subset_closure (hCD (hHsub hxH)))

end WeightedCalderon.Accessibility
namespace WeightedCalderon.PhysicalExterior
open Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open WeightedCalderon.ConductivityMetric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem joined_metric_eq_original_on_accessible_interior
    {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    (T : Set (Space n)) (G : CalderonN.MetricField n)
    (hT : T ⊆ exteriorAccessible D.carrier a)
    (hG : EqOn G (linearizedMetric p γ a)
      (boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space n))))) :
    EqOn G (linearizedMetric p γ a) ((D.carrier : Set (Space n)) ∩ T) := by
  intro x hx
  exact hG (domain_inter_exteriorAccessible_subset_boundaryJoinedRegular D a ha
    ⟨hx.1,hT hx.2⟩)

theorem joined_metric_divergenceCoeff_eq_original_on_accessible_interior
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 3 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n))))
    (T : Set (Space n)) (G : CalderonN.MetricField n)
    (hT : T ⊆ exteriorAccessible D.carrier a)
    (hG : EqOn G (linearizedMetric p γ a)
      (boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space n))))) :
    ∀ x ∈ (D.carrier : Set (Space n)) ∩ T, ∀ i j,
      CalderonN.divergenceCoeff G x i j =
        LinearizedLocal.coefficient p γ a i j x := by
  have hEq := joined_metric_eq_original_on_accessible_interior D p γ a ha T G hT hG
  intro x hx i j
  have hxR := domain_inter_exteriorAccessible_subset_boundaryJoinedRegular D a ha
    ⟨hx.1,hT hx.2⟩
  have hNon := (boundaryJoinedRegular_subset_regular D.carrier a
    (frontier (D.carrier : Set (Space n))) hxR).2
  have hh := divergenceCoeff_linearized hn p hp γ a x
    (hγ.2 x (subset_closure hx.1)) hNon i j
  simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hEq hx] using! hh

end WeightedCalderon.PhysicalExterior
end
