module

public import GlobalTensorH2
public import PDE.Elliptic.Regularity.Global.HigherOrder
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Every finite boundary Sobolev order for actual smooth SPD coefficient
graphs. Original smooth domain geometry constructs the actual higher atlas;
compact positivity constructs the strict uniform lower constant. Coefficient
graphs of different orders agree under genuine order restriction.
Reuse: pinned Apache-2.0 PDEAtlas finite boundary regularity and graph
restriction; Mathlib AE/Lp uniqueness. New bridge: Codex AI.
No arbitrary nonlinear boundary coefficient smoothness is inferred. -/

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

theorem globalSmoothTensorGraph_lowerOrder
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {k l : ℕ} (hkl : k ≤ l) (i j : Fin (m+1)) :
    lowerOrderCLM (n := m+1) (k := k) (m := l) (p := ∞)
      (Ω := (D.carrier : Set (Space (m+1)))) hkl
      (globalSmoothTensorGraph D G hG l i j) =
        globalSmoothTensorGraph D G hG k i j := by
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  change baseRepresentative
      (lowerOrderCLM (n := m+1) (k := k) (m := l) (p := ∞)
        (Ω := (D.carrier : Set (Space (m+1)))) hkl
        (globalSmoothTensorGraph D G hG l i j))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        baseRepresentative (globalSmoothTensorGraph D G hG k i j)
  rw [baseRepresentative_lowerOrderCLM]
  exact (globalSmoothTensorGraph_base_ae D G hG l i j).trans
    (globalSmoothTensorGraph_base_ae D G hG k i j).symm

theorem globalSmoothTensor_exists_higher
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (k : ℕ) (F : W^{k,2}((D.carrier : Set (Space (m+1)))))
    (u : H¹₀((D.carrier : Set (Space (m+1)))))
    (hu : IsWeakDivergenceSolution
      (fun i j => ((globalSmoothTensorGraph D G hG (k+1) i j :
        WkpAmbientOn (m+1) (k+1) ∞ (D.carrier : Set (Space (m+1))))
          (baseIndex (m+1) (k+1)) :
            DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1)))))
      ((F : WkpAmbientOn (m+1) k 2 (D.carrier : Set (Space (m+1))))
        (baseIndex (m+1) k) :
          DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) u) :
    ∃ U : W^{k+2,2}((D.carrier : Set (Space (m+1)))),
      wkpBaseCoordinateCLM U = baseCoordCLM u := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨atlas,hchart,hinv⟩ :=
    (source_domain_all_order_graph_boundary D (k+2)).exists_higherOrderBoundaryAtlas
      k D.carrier.isOpen D.bounded
  obtain ⟨α,hα,hbound,_⟩ := global_smoothSPD_classical_boundary_data D G hG
  obtain ⟨U,hU⟩ := exists_global_higherOrder_of_isWeakDivergenceSolution k
    atlas hchart hinv (globalSmoothTensorGraph D G hG (k+1)) G
    (globalSmoothTensorGraph_base_ae D G hG (k+1))
    (fun i j => (contDiffOn_univ.mp (hG.1 i j)).of_le (by simp))
    F u hu α hα hbound
  refine ⟨U,?_⟩
  apply Lp.ext
  exact hU

end WeightedCalderon.ConductivityMetric
end
