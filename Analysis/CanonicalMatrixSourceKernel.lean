module
public import ActualMatrixOffdiagonalKernel
public import ActualCompactSourceRepresentation

/-! A fixed SOURCE-CONSTRUCTED kernel for the actual arbitrary smooth-SPD
native matrix inverse. Its complete compact-source reading includes every
rough L2 load with compact support away from the observation pole.
The cover, positivity and kernel are proved constructions, not inputs.
Codex AI; attributed native inverse, genuine
two-cutoff kernel, coherence, support and maximum-principle proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆D.carrier)
local notation "Q" => matrixDirichletSource (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA

include hT hTD in
theorem actualMatrixSourceKernelCover (q : Space (m+1) × Space (m+1))
    (hq : q∈regularOffDiagonal T) :
    ∃ r : ActualSourceKernelRectangle D Q T,q.1∈r.V ∧ q.2∈r.U :=
  exists_actual_source_kernel_rectangle_at
    D C hC hA T hT hTD q.1 q.2 hq.1 hq.2.1 hq.2.2

def actualMatrixSourceKernel : Space (m+1) × Space (m+1) → ℝ :=
  actualPatchedSourceKernel D Q T (actualMatrixSourceKernelCover D C hC hA T hT hTD)

local notation "G" => actualMatrixSourceKernel D C hC hA T hT hTD
local notation "cover" => actualMatrixSourceKernelCover D C hC hA T hT hTD

theorem actualMatrixSourceKernel_properties :
    ContDiffOn ℝ ∞ G (regularOffDiagonal T) ∧ Measurable G ∧
      (∀ x y,G (x,y)=G (y,x)) ∧
      (∀ q,q∉regularOffDiagonal T → G q=0) ∧
      (∀ q,0 ≤ G q) ∧
      ∀ (K : Set (Space (m+1))) (_hK : IsCompact K) (_hKT : K⊆T)
        (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))),
      (∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        y∉K → F y=0) →
      ∀ x ∈ T,x∉K →
        ∃ V : Opens (Space (m+1)),x∈V ∧ (V : Set (Space (m+1)))⊆D.carrier ∧
          ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
            f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
              (baseCoordCLM (Q F) : Space (m+1) → ℝ) ∧
            Integrable (fun y => F y*G (x,y))
              (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
            (∫ y,F y*G (x,y) ∂SobolevSpace.domainMeasure (m+1)
              (D.carrier : Set (Space (m+1))))=f x := by
  have hpos : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),0 ≤ F x) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        0 ≤ baseCoordCLM (Q F) x :=
    matrixDirichletSource_nonnegative (Nat.succ_pos m)
      (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
  exact ⟨actualPatchedSourceKernel_contDiffOn D Q T cover,
    actualPatchedSourceKernel_measurable D Q T cover hT,
    actualPatchedSourceKernel_symmetric D Q T cover,
    actualPatchedSourceKernel_zero_outside D Q T cover,
    actualPatchedSourceKernel_nonnegative hpos cover,
    actualPatchedSourceKernel_represents_compact_source D C hC hA T hT hTD cover⟩

end WeightedCalderon.PhysicalExterior
