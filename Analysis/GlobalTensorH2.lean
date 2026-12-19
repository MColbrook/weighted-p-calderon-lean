module

public import GlobalTensorSobolevData
public import PDE.Elliptic.Regularity.Global.H2

/-! Actual global H2 regularity for the genuine smooth SPD tensor graphs
on the original smooth bounded domain. The required finite atlas and
strict uniform lower constant are constructed from original geometry
and compact positivity. No desired solution regularity is a premise.
Reuse: pinned Apache-2.0 PDEAtlas finite boundary atlas/H2 theorem;
the compact tensor construction retains its original attribution.
Author of this bridge: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

theorem globalSmoothTensor_exists_H2
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (u : H¹₀((D.carrier : Set (Space (m+1)))))
    (hu : IsWeakDivergenceSolution
      (fun i j => ((globalSmoothTensorGraph D G hG 1 i j :
        WkpAmbientOn (m+1) 1 ∞ (D.carrier : Set (Space (m+1))))
          (baseIndex (m+1) 1) :
            DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))) F u) :
    ∃ U : W^{2,2}((D.carrier : Set (Space (m+1)))),
      wkpBaseCoordinateCLM U = baseCoordCLM u := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨atlas,_hchart,_hinv⟩ :=
    (source_domain_all_order_graph_boundary D 2).exists_higherOrderBoundaryAtlas
      0 D.carrier.isOpen D.bounded
  obtain ⟨α,hα,hbound,_⟩ := global_smoothSPD_classical_boundary_data D G hG
  obtain ⟨U,hU⟩ := exists_global_h2_of_isWeakDivergenceSolution atlas
    (globalSmoothTensorGraph D G hG 1) G
    (globalSmoothTensorGraph_base_ae D G hG 1)
    (fun i j => (contDiffOn_univ.mp (hG.1 i j)).of_le (by simp))
    F u hu α hα hbound
  refine ⟨U,?_⟩
  apply Lp.ext
  exact hU

end WeightedCalderon.ConductivityMetric
end
