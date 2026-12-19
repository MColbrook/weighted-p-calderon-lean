module
public import ActualPatchedSourceKernel
public import ActualKernelRectangleGreenIdentification
public import ActualCompactMatchedKernelWindow

/-! A genuine SAME-Q rectangle patch equals every selected matched window
pointwise away from the diagonal. Rectangles inside the queried true room
are CONSTRUCTED by the source factory; their tensor action identifies them
with that window's SAME-Q distribution. No patched-kernel equality or
source equivalence is assumed. Codex AI;
Physical's actual rectangle patching and tensor-density uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem actualPatchedSourceKernel_eq_matched_window
    (D0 D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set X) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (T : Set X)
    (cover : ∀ q∈WeightedCalderon.SuperquadraticSource.regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle D Q T,q.1∈r.V ∧ q.2∈r.U)
    (localCover : ∀ (N : Opens X),(N : Set X)⊆T →
      ∀ q∈OffDiagonal (N : Set X),
      ∃ r : ActualSourceKernelRectangle D Q T,
        q.1∈r.V ∧ q.2∈r.U ∧ r.V≤N ∧ r.U≤N)
    (C : MetricField (m+1)) (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic
      (w1MatrixBase (WeightedCalderon.ConductivityMetric.globalSmoothTensorGraph D C hC 1)) α)
    (V : Set X) (w : ActualMatchedKernelWindow D0 D C hC hA Q V)
    (hwT : (w.room : Set X)⊆T) :
    EqOn (actualPatchedSourceKernel D Q T cover)
      (actualMatchedKernelFunction D C hC hA w.residual)
      (OffDiagonal (w.room : Set X)) := by
  intro q hq
  obtain ⟨r,hx,hy,hVN,hUN⟩ := localCover w.room hwT q hq
  have hEq := actual_source_kernel_rectangle_eq_selected_green
    D Q T r w.room w.inside hVN hUN
      (matchedSourceKernelDistribution D C hC hA w.residual w.room)
      (actualMatchedKernelFunction D C hC hA w.residual)
      w.regular (fun Ψ => (w.function_action Ψ).2) w.tensor_source
  exact (actualPatchedSourceKernel_eq_on_rectangle D Q T cover r ⟨hx,hy⟩).trans
    (hEq ⟨hx,hy⟩)

end WeightedCalderon.PhysicalExterior
