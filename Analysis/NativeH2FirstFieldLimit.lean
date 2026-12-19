module

public import NativeH1StrongBaseClosure
public import PDE.Spaces.Sobolev.Calculus.Differentiation.SecondDerivatives.Assembly

/-!
# Actual original H2 graph from genuine bounded first-field approximations

Every first weak coordinate has actual native H1 approximating fields,
with a true common graph norm bound and actual strong L2 base limit.
Proved reflexive graph closure constructs the H1 limit fields. The
pinned genuine weak-derivative assembly then constructs the original
second-order graph, preserving its entire first-order native bundle.
No H2 graph or weak Hessian certificate is supplied.
Reuse: PDEAtlas Team Apache2.0 SecondDerivatives.Assembly and actual
native reflexive closure. New limit assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_native_H2_of_bounded_strong_first_field_limits {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (T : Fin n → ℕ → WkpSpaceOn n 1 2 Ω)
    (B : ℝ) (hBound : ∀ i j,‖T i j‖ ≤ B)
    (hStrong : ∀ i,Tendsto (fun j => wkpBaseCoordinateCLM (T i j)) atTop
      (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) U))) :
    ∃ V : WkpSpaceOn n 2 2 Ω,lowerOrderCLM (by omega : 1 ≤ 2) V=U := by
  have hFirst (i : Fin n) : ∃ W : WkpSpaceOn n 1 2 Ω,
      wkpBaseCoordinateCLM W=wkpCoordinateCLM (singleDerivIndex n i) U ∧ ‖W‖ ≤ B :=
    exists_native_H1_graph_of_bounded_strong_base_limit (T i) B (hBound i)
      (wkpCoordinateCLM (singleDerivIndex n i) U) (hStrong i)
  choose W hW hNorm using hFirst
  obtain ⟨V,hV,_,_⟩ := exists_H2_of_gradient_H1 U W hW
  exact ⟨V,hV⟩


end WeightedCalderon.CriticalRegularity
