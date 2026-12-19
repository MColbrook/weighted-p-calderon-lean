module
public import HalfspaceVerticalBallValue
public import NativeFirstFieldGradientIdentity
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialNormal
import Mathlib.Tactic

/-! The genuine vertical value estimate for the SAME actual H2 source graph.
The normal field in the accepted source finite alternative is identified with
the actual lower-order weak derivative by its proved native coordinate identity.
Actual tangential-normal coordinates are identified with the ACL split. No
trace identity, classical unknown or value bound is supplied as an input.
Codex AI; attributed imported native graph identities. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Slices
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem joinCoordinate_last_eq_tangential_normal {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m)×ℝ) :
    joinCoordinate (Fin.last m) p=joinTangentialNormal p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [joinCoordinate_apply_same,joinTangentialNormal_last]
  · simpa only [Fin.succAbove_last,joinTangentialNormal_castSucc] using
      joinCoordinate_apply_succAbove (Fin.last m) p j

theorem splitCoordinate_last_eq_tangential_normal {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    splitCoordinate (Fin.last m) x=splitTangentialNormal x := by
  apply Prod.ext
  · ext j
    simp only [splitCoordinate_fst_apply,splitTangentialNormal_fst_apply,Fin.succAbove_last]
  · rfl

theorem exists_actual_native_halfspace_vertical_value_bound {m : ℕ} :
    ∃ B : ℝ,1≤B ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r M : ℝ),0<r → 0≤M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈Metric.ball (joinTangentialNormal (z,0)) r →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤M) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        dist (splitTangentialNormal x).1 z<r/(4*B) ∧
          0<x (Fin.last m) ∧ x (Fin.last m)≤r/(4*B) →
        |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x-
          f (joinTangentialNormal ((splitTangentialNormal x).1,0))|
            ≤M*x (Fin.last m) := by
  obtain ⟨B,hB,hBound⟩ := exists_actual_halfspace_vertical_value_bound_on_ball (m := m)
  refine ⟨B,hB,?_⟩
  intro W H hW f hf hfc hH z r M hr hM hcap
  have hcapLow : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈Metric.ball (joinCoordinate (Fin.last m) (z,0)) r →
      |wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m))
        (lowerOrderCLM (by omega : 1≤2) W+lowerOrderCLM (by omega : 1≤2) H) x|≤M := by
    rw [native_first_field_base_eq_lower_coordinate] at hcap
    simpa only [map_add,joinCoordinate_last_eq_tangential_normal] using hcap
  have hv := hBound (lowerOrderCLM (by omega : 1≤2) W)
    (lowerOrderCLM (by omega : 1≤2) H) hW f hf hfc hH z r M hr hM hcapLow
  simpa only [map_add,joinCoordinate_last_eq_tangential_normal,
    splitCoordinate_last_eq_tangential_normal] using hv

end WeightedCalderon.CriticalRegularity
