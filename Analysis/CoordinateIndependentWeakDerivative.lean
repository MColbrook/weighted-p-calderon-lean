module
public import PDE.Spaces.Sobolev.Calculus.Slicing.ACLConverse
public import PDE.Spaces.Sobolev.Calculus.IntegrationByParts.Constant
import Mathlib.Tactic

/-! Directional weak derivatives of actual coordinate-independent fields.
A bounded normal sign field is discontinuous across the face but is constant
on every tangent line. The genuine ACL converse recovers exactly its tangent
weak derivative; it does not assert a full H1 gradient for that sign field.
PDEAtlas Team Apache-2.0 ACL converse and genuine H10 integration by parts,
and Mathlib constant-line calculus, are reused. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Slices
open scoped ENNReal InnerProductSpace Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem hasWeakDerivativeOn_zero_of_coordinate_independent {m : ℕ}
    (i : Fin (m+1)) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : LocallyIntegrableOn f Set.univ volume)
    (hline : ∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      f (joinCoordinate i (y,t)) = f (joinCoordinate i (y,0))) :
    HasWeakDerivativeOn Set.univ [i] f (fun _ => (0 : ℝ)) := by
  have hz : LocallyIntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin (m+1)) => (0 : ℝ)) Set.univ volume :=
    (continuous_const.locallyIntegrable).locallyIntegrableOn Set.univ
  apply hasWeakDerivativeOn_of_locallyIntegrable_ae_coordinate_acl i hf hz
    (r := fun y _ => f (joinCoordinate i (y,0)))
  · exact Filter.Eventually.of_forall fun y =>
      Filter.Eventually.of_forall fun t => (hline y t).symm
  · refine Filter.Eventually.of_forall fun y a b => ?_
    simp only [AbsolutelyContinuousOnInterval,dist_self,Finset.sum_const_zero]
    exact tendsto_const_nhds
  · refine Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun t => ?_
    exact hasDerivAt_const t (f (joinCoordinate i (y,0)))

theorem inner_coordinate_independent_derivCoordCLM_eq_zero {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    (i : Fin (m+1)) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : LocallyIntegrableOn f Set.univ volume)
    (hline : ∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      f (joinCoordinate i (y,t)) = f (joinCoordinate i (y,0)))
    (q : DerivLp (m+1) 2 O)
    (hq : (q : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) O] f)
    (V : H10SpaceOn (m+1) O) :
    ⟪q,derivCoordCLM i V⟫_ℝ = 0 := by
  have hweak := (hasWeakDerivativeOn_zero_of_coordinate_independent i f hf hline).mono hO
    (Set.subset_univ O)
  have hqweak := hweak.congr_ae hq.symm
    (Lp.coeFn_zero ℝ (2 : ENNReal) (domainMeasure (m+1) O)).symm
  simpa using weakDerivative_integrationByParts_H10 i q 0 hqweak V

end WeightedCalderon.CriticalRegularity
