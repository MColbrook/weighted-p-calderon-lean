module
public import CanonicalMatrixSourceKernel

/-! ONE genuine compact-SPD lower constant simultaneously controls the
actual native L-infinity graph and the literal pointwise smooth tensor.
This keeps the SAME actual inverse fixed for both local kernels and
strong smooth-source readings. Codex AI;
joint packaging adapts the attributed proof in GlobalTensorSobolevData
and reuses actual compact positivity, not a lower-bound certificate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open SobolevSpace.GraphSpace.BoundaryRegularity
open MeasureTheory Set Filter
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_joint_native_pointwise_ellipticity
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C) :
    ∃ (α : ℝ) (_hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α),
      ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (C x) α := by
  obtain ⟨α,hα,hbound,_⟩ := global_smoothSPD_classical_boundary_data D C hC
  refine ⟨α,⟨hα,?_⟩,hbound⟩
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),∀ i j : Fin (m+1),
      w1MatrixBase (globalSmoothTensorGraph D C hC 1) i j x=C x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      globalSmoothTensorGraph_base_ae D C hC 1 i j
  filter_upwards [hrows,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
  intro ξ
  simp_rw [hx]
  have hb := hbound x hxD ξ
  change α*(∑ i,ξ i*ξ i) ≤ _ at hb
  calc
    _ ≤ principalEnergy (C x) ξ := hb
    _ = _ := by
      unfold principalEnergy
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end WeightedCalderon.PhysicalExterior
