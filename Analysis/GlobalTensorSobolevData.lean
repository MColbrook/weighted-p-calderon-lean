module

public import CollarSmoothTensorData

/-! Actual all-order Sobolev coefficient graphs of the constructed smooth
global SPD tensor. The original matrix entries and every derivative are
genuine AE representatives. Uniform coercivity is derived from compact
positivity, not supplied as a certificate.
Reuse: PDEAtlas ContDiffUpToBoundary and variational L-infinity classes
(Apache-2.0), Mathlib finite AE products and the attributed compact bound.
New interface: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

def globalSmoothTensorGraph
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (k : ℕ) (i j : Fin (m+1)) :
    W^{k,∞}((D.carrier : Set (Space (m+1)))) :=
  (global_smooth_contDiffUpToBoundary D.bounded
    (contDiffOn_univ.mp (hG.1 i j)) k).toWkpSpaceOn D.carrier.isOpen D.bounded ∞

theorem globalSmoothTensorGraph_row_ae
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (k : ℕ) (i j : Fin (m+1)) (α : DerivIndex (m+1) k) :
    (((globalSmoothTensorGraph D G hG k i j :
      WkpAmbientOn (m+1) k ∞ (D.carrier : Set (Space (m+1)))) α) :
        Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        PDE.iteratedPartialDeriv α.toList (fun x => G x i j) :=
  (global_smooth_contDiffUpToBoundary D.bounded
    (contDiffOn_univ.mp (hG.1 i j)) k).toWkpSpaceOn_apply_ae
      D.carrier.isOpen D.bounded ∞ α

theorem globalSmoothTensorGraph_base_ae
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (k : ℕ) (i j : Fin (m+1)) :
    (((globalSmoothTensorGraph D G hG k i j :
      WkpAmbientOn (m+1) k ∞ (D.carrier : Set (Space (m+1)))) (baseIndex (m+1) k)) :
        Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => G x i j := by
  simpa only [baseIndex_toList,PDE.iteratedPartialDeriv] using
    globalSmoothTensorGraph_row_ae D G hG k i j (baseIndex (m+1) k)

theorem globalSmoothTensorGraph_exists_uniformlyElliptic
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (k : ℕ) :
    ∃ α : ℝ, AEUniformlyElliptic
      (fun i j => ((globalSmoothTensorGraph D G hG k i j :
        WkpAmbientOn (m+1) k ∞ (D.carrier : Set (Space (m+1))))
          (baseIndex (m+1) k) : DerivLp (m+1) ∞
            (D.carrier : Set (Space (m+1))))) α := by
  obtain ⟨α,hα,hbound,_⟩ := global_smoothSPD_classical_boundary_data D G hG
  refine ⟨α,hα,?_⟩
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))), ∀ i j : Fin (m+1),
      ((globalSmoothTensorGraph D G hG k i j :
        WkpAmbientOn (m+1) k ∞ (D.carrier : Set (Space (m+1))))
          (baseIndex (m+1) k) : DerivLp (m+1) ∞
            (D.carrier : Set (Space (m+1)))) x = G x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      globalSmoothTensorGraph_base_ae D G hG k i j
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
end
