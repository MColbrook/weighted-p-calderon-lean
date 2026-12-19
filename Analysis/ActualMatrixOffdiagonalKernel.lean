module
public import ActualSourceKernelPositive
public import MatrixDirichletSourcePositive

/-! SOURCE-ONLY construction of ONE nonnegative, symmetric, measurable kernel
for the ACTUAL fixed native Dirichlet inverse of any globally smooth SPD
conductivity, jointly smooth off the diagonal. Its local cross-room
representations hold for EVERY rough L2 load in BOTH directions.
All covering rectangles are constructed from C and the actual PDE; none
is supplied. No pole integrability, distribution point-source equation,
boundary Green law or nonlinear conductivity matching is inferred.
Codex AI; reuses the actual matrix maximum principle
and the attributed genuine cutoff/Riesz/coherence patching proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_matrix_positive_offdiagonal_kernel
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T ⊆ D.carrier) :
    let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
    ∃ G : Space (m+1) × Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ G (regularOffDiagonal T) ∧ Measurable G ∧
      (∀ x y,G (x,y)=G (y,x)) ∧
      (∀ q,q ∉ regularOffDiagonal T → G q=0) ∧
      (∀ q,0 ≤ G q) ∧
      ∀ x ∈ T,∀ y ∈ T,x ≠ y →
        ∃ r : ActualSourceKernelRectangle D Q T,
          x ∈ r.V ∧ y ∈ r.U ∧
          EqOn G r.kernel ((r.V : Set (Space (m+1))) ×ˢ (r.U : Set (Space (m+1)))) ∧
          (∀ F : DerivLp (m+1) 2 (r.U : Set (Space (m+1))),
            ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
              f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))]
                (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
                  (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F)) :
                    Space (m+1) → ℝ) ∧
              ∀ a ∈ r.V,Integrable (fun b => F b*G (a,b))
                (SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))) ∧
                (∫ b,F b*G (a,b) ∂SobolevSpace.domainMeasure (m+1)
                  (r.U : Set (Space (m+1))))=f a) ∧
          (∀ F : DerivLp (m+1) 2 (r.V : Set (Space (m+1))),
            ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
              f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))]
                (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
                  (r.V : Set (Space (m+1))) r.V.isOpen.measurableSet F)) :
                    Space (m+1) → ℝ) ∧
              ∀ a ∈ r.U,Integrable (fun b => F b*G (a,b))
                (SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))) ∧
                (∫ b,F b*G (a,b) ∂SobolevSpace.domainMeasure (m+1)
                  (r.V : Set (Space (m+1))))=f a) := by
  dsimp only
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
  have cover : ∀ q ∈ regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle D Q T,q.1 ∈ r.V ∧ q.2 ∈ r.U := by
    intro q hq
    exact exists_actual_source_kernel_rectangle_at
      D C hC hA T hT hTD q.1 q.2 hq.1 hq.2.1 hq.2.2
  let G := actualPatchedSourceKernel D Q T cover
  have hpos : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),0 ≤ F x) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        0 ≤ baseCoordCLM (Q F) x :=
    matrixDirichletSource_nonnegative (Nat.succ_pos m)
      (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded A hA
  refine ⟨G,actualPatchedSourceKernel_contDiffOn D Q T cover,
    actualPatchedSourceKernel_measurable D Q T cover hT,
    actualPatchedSourceKernel_symmetric D Q T cover,
    actualPatchedSourceKernel_zero_outside D Q T cover,
    actualPatchedSourceKernel_nonnegative hpos cover,?_⟩
  intro x hx y hy hne
  obtain ⟨r,hxV,hyU⟩ := cover (x,y) ⟨hx,hy,hne⟩
  exact ⟨r,hxV,hyU,actualPatchedSourceKernel_eq_on_rectangle D Q T cover r,
    actualPatchedSourceKernel_source_representation D Q T cover r,
    actualPatchedSourceKernel_source_representation D Q T cover r.flip⟩

end WeightedCalderon.PhysicalExterior
