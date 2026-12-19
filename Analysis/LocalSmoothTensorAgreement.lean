module

public import GlobalTensorHigherRegularity
public import LinearizedLocalCoefficients

/-! Every actual Sobolev coefficient graph of a genuine smooth extension
has the literal DJ base coefficient on the PHYSICAL region of agreement.
This uses true AE graph representatives; no coefficient/PDE certificate
or bound on the original tensor outside that region is supplied.
Author: Codex AI. Reuses the attributed actual
PDEAtlas graph and Frechet-tensor coefficient constructions. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

theorem globalSmoothTensorGraph_local_DJ_ae
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (V : Set (Space (m+1)))
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ V))
    (k : ℕ) (i j : Fin (m+1)) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      x ∈ V →
        wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG k i j) x =
          LinearizedLocal.coefficient p γ a i j x := by
  filter_upwards [globalSmoothTensorGraph_base_ae D G hG k i j,
    ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxΩ hxV
  exact hx.trans (congrArg (fun Q : CalderonN.Mat (m+1) => Q i j)
    (hGmatch ⟨hxΩ,hxV⟩))

end WeightedCalderon.ConductivityMetric
end
