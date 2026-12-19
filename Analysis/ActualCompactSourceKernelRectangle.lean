module
public import FixedMatrixInverseCompactRectangle

/-! One ACTUAL fixed native inverse rectangle contains the ENTIRE compact
source support and a separated observation point. No connectedness or
nonemptiness of the compact support, partition certificate or supplied
Green germ is required. Codex AI; reuses the
genuine compact-set cutoff/kernel construction with source attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_source_kernel_rectangle_for_compact
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T ⊆ D.carrier)
    (S : Set (Space (m+1))) (hS : IsCompact S) (hST : S ⊆ T)
    (x : Space (m+1)) (hx : x ∈ T) (hxS : x ∉ S) :
    let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
    ∃ r : ActualSourceKernelRectangle D Q T,
      S ⊆ (r.U : Set (Space (m+1))) ∧ x ∈ r.V := by
  dsimp only
  obtain ⟨V,U,hxV,hSU,hVc,hUc,hVT,hUT,hsep,K,hK,hKc,hKsym,hLp,hCol,hF,hR⟩ :=
    exists_fixed_matrix_inverse_compact_rectangle D C hC hA T hT hTD S hS hST x hx hxS
  refine ⟨{
    U := U, V := V, compactU := hUc, compactV := hVc,
    closureU := hUT, closureV := hVT,
    insideU := subset_closure.trans (hUT.trans hTD),
    insideV := subset_closure.trans (hVT.trans hTD),
    separated := hsep.symm, kernel := K, smooth := hK,
    compactKernel := hKc, symmetric := hKsym,
    sourceLp := hLp, reverseLp := ?_, forward := hF, reverse := hR }, hSU, hxV⟩
  intro x
  have heq : (fun y => K (x,y)) = (fun y => K (y,x)) :=
    funext (fun y => hKsym x y)
  rw [heq]
  exact hCol x

end WeightedCalderon.PhysicalExterior
