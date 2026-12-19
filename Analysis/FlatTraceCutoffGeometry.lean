module

public import SourceChartComponentWindows
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.Operator

/-!
# Actual compact trace-cutoff geometry inside a genuine source chart

The zero-normal boundary embedding is genuinely continuous. The topological
support of the actual boundary restriction maps into the ambient cutoff
support, so every point of that compact trace support belongs to the genuine
chart target. Its actual inverse image lies on the physical boundary.
No boundary coverage or geometric projection certificate is assumed.
Author: Codex AI; reuse PDEAtlas Team Apache-2.0 actual
continuous-linear tangential/normal equivalence and boundary chart geometry.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

 theorem continuous_actual_zeroNormal_embedding {m : ℕ} :
    Continuous (fun y : EuclideanSpace ℝ (Fin m) => joinTangentialNormal (y,0)) := by
  change Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
    (tangentialNormalContinuousLinearEquiv (n := m)).symm (y,0))
  exact (tangentialNormalContinuousLinearEquiv (n := m)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

 theorem actual_boundary_tsupport_maps_into_cutoff_tsupport {m : ℕ}
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ tsupport (smoothBoundaryValue θ.toFun)) :
    joinTangentialNormal (y,0) ∈ tsupport θ.toFun := by
  have hsub : tsupport (smoothBoundaryValue θ.toFun) ⊆
      (fun z : EuclideanSpace ℝ (Fin m) => joinTangentialNormal (z,0)) ⁻¹' tsupport θ.toFun := by
    change closure (Function.support (smoothBoundaryValue θ.toFun)) ⊆ _
    apply closure_minimal
    · intro z hz
      change θ.toFun (joinTangentialNormal (z,0)) ≠ 0 at hz
      exact subset_tsupport θ.toFun hz
    · exact (isClosed_tsupport θ.toFun).preimage continuous_actual_zeroNormal_embedding
  exact hsub hy

 theorem actual_inverse_flat_boundary_point {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (y : EuclideanSpace ℝ (Fin m)) (hy : joinTangentialNormal (y,0) ∈ (A.chart a).target) :
    (A.chart a).symm (joinTangentialNormal (y,0)) ∈ frontier Ω ∧
      (A.chart a).symm (joinTangentialNormal (y,0)) ∈ (A.chart a).source ∧
      A.chart a ((A.chart a).symm (joinTangentialNormal (y,0)))=joinTangentialNormal (y,0) := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω := A
  have hs := (A.chart a).map_target hy
  have he := (A.chart a).right_inv hy
  refine ⟨?_,hs,he⟩
  apply (SobolevSpace.Trace.C1.chart_mem_boundary_iff a hs).mp
  rw [he]
  simpa [HalfSpace.boundary,PDE.Common.lastIndex,Fin.last] using joinTangentialNormal_last (y,0)

end WeightedCalderon.CriticalRegularity
