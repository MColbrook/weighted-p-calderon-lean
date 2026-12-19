module
public import HalfspaceAffineVerticalBallValue
public import NativeHalfspaceVerticalValue

/-! Affine vertical values of the SAME native H2 source state. The genuine
normal weak row is identified with the ACL derivative. No normal slope,
boundary value, or continuous unknown is supplied as a certificate.
Codex AI; reuses proved native graph identities. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Slices
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_halfspace_vertical_affine_value_bound {m : ℕ} :
    ∃ B : ℝ,1≤B ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r c M : ℝ),0<r → 0≤M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈Metric.ball (joinTangentialNormal (z,0)) r →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x-c|≤M) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        dist (splitTangentialNormal x).1 z<r/(4*B) ∧
          0<x (Fin.last m) ∧ x (Fin.last m)≤r/(4*B) →
        |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x-
          f (joinTangentialNormal ((splitTangentialNormal x).1,0))-c*x (Fin.last m)|
            ≤M*x (Fin.last m) := by
  obtain ⟨B,hB,hBound⟩ := exists_actual_halfspace_vertical_affine_value_bound_on_ball (m := m)
  refine ⟨B,hB,?_⟩
  intro W H hW f hf hfc hH z r c M hr hM hcap
  have hcapLow : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈Metric.ball (joinCoordinate (Fin.last m) (z,0)) r →
      |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m))
        (lowerOrderCLM (by omega : 1≤2) W+lowerOrderCLM (by omega : 1≤2) H) x-c|≤M := by
    rw [native_first_field_base_eq_lower_coordinate] at hcap
    simpa only [map_add,joinCoordinate_last_eq_tangential_normal] using hcap
  have hv := hBound (lowerOrderCLM (by omega : 1≤2) W)
    (lowerOrderCLM (by omega : 1≤2) H) hW f hf hfc hH z r c M hr hM hcapLow
  simpa only [map_add,joinCoordinate_last_eq_tangential_normal,
    splitCoordinate_last_eq_tangential_normal] using hv

end WeightedCalderon.CriticalRegularity
