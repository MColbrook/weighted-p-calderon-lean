module
public import GlobalTensorSobolevData
public import MatrixSourceCutoffResolvent

/-! Compact positivity constructs ONE shared lower constant for BOTH the
actual native L-infinity matrix and its true pointwise smooth representative.
No extra pointwise ellipticity premise is needed in source applications.
Codex AI, adapting the attributed compact-SPD and
GlobalTensorSobolevData actual-graph proof (Mathlib/PDEAtlas and project authors). -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smoothMatrix_shared_ellipticity {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G) :
    ∃ α : ℝ,
      AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (G x) α := by
  obtain ⟨α,hα,hbound,_⟩ := global_smoothSPD_classical_boundary_data D G hG
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),∀ i j : Fin (m+1),
      w1MatrixBase (globalSmoothTensorGraph D G hG 1) i j x=G x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      globalSmoothTensorGraph_base_ae D G hG 1 i j
  refine ⟨α,⟨hα,?_⟩,hbound⟩
  filter_upwards [hrows,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxΩ
  intro ξ
  simp_rw [hx]
  have hb := hbound x hxΩ ξ
  change α * (∑ i, ξ i * ξ i) ≤ _ at hb
  calc
    _ ≤ principalEnergy (G x) ξ := hb
    _ = _ := by
      unfold principalEnergy
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

end WeightedCalderon.ConductivityMetric
