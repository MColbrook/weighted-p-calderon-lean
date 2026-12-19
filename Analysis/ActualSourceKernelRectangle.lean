module
public import FixedMatrixInverseKernelRectangle

/-! Output data for genuine fixed-source kernel rectangles. This record is
constructed below from an actual globally smooth SPD conductivity and ONE
fixed native Dirichlet inverse. It is not a caller-supplied Green germ.
Codex AI; reuses the proved two-cutoff kernel
construction and its actual native weak-form and Riesz-kernel proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

structure ActualSourceKernelRectangle
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1))) where
  U : Opens (Space (m+1))
  V : Opens (Space (m+1))
  compactU : IsCompact (closure (U : Set (Space (m+1))))
  compactV : IsCompact (closure (V : Set (Space (m+1))))
  closureU : closure (U : Set (Space (m+1))) ⊆ T
  closureV : closure (V : Set (Space (m+1))) ⊆ T
  insideU : (U : Set (Space (m+1))) ⊆ D.carrier
  insideV : (V : Set (Space (m+1))) ⊆ D.carrier
  separated : Disjoint (closure (U : Set (Space (m+1))))
    (closure (V : Set (Space (m+1))))
  kernel : Space (m+1) × Space (m+1) → ℝ
  smooth : ContDiff ℝ ∞ kernel
  compactKernel : HasCompactSupport kernel
  symmetric : ∀ x y, kernel (x,y) = kernel (y,x)
  sourceLp : ∀ x, MemLp (fun y => kernel (x,y)) 2
    (SobolevSpace.domainMeasure (m+1) (U : Set (Space (m+1))))
  reverseLp : ∀ x, MemLp (fun y => kernel (x,y)) 2
    (SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1))))
  forward : ∀ F : DerivLp (m+1) 2 (U : Set (Space (m+1))),
    ∃ f : Space (m+1) → ℝ, ContDiff ℝ ∞ f ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
        (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
          (U : Set (Space (m+1))) U.isOpen.measurableSet F)) : Space (m+1) → ℝ) ∧
      ∀ x, Integrable (fun y => F y * kernel (x,y))
        (SobolevSpace.domainMeasure (m+1) (U : Set (Space (m+1)))) ∧
        (∫ y, F y * kernel (x,y) ∂SobolevSpace.domainMeasure (m+1)
          (U : Set (Space (m+1)))) = f x
  reverse : ∀ F : DerivLp (m+1) 2 (V : Set (Space (m+1))),
    ∃ f : Space (m+1) → ℝ, ContDiff ℝ ∞ f ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (U : Set (Space (m+1)))]
        (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
          (V : Set (Space (m+1))) V.isOpen.measurableSet F)) : Space (m+1) → ℝ) ∧
      ∀ x, Integrable (fun y => F y * kernel (x,y))
        (SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))) ∧
        (∫ y, F y * kernel (x,y) ∂SobolevSpace.domainMeasure (m+1)
          (V : Set (Space (m+1)))) = f x

def ActualSourceKernelRectangle.flip
    {D : SmoothBoundedDomain (m+1)}
    {Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))}
    {T : Set (Space (m+1))} (r : ActualSourceKernelRectangle D Q T) :
    ActualSourceKernelRectangle D Q T where
  U := r.V
  V := r.U
  compactU := r.compactV
  compactV := r.compactU
  closureU := r.closureV
  closureV := r.closureU
  insideU := r.insideV
  insideV := r.insideU
  separated := r.separated.symm
  kernel := r.kernel
  smooth := r.smooth
  compactKernel := r.compactKernel
  symmetric := r.symmetric
  sourceLp := r.reverseLp
  reverseLp := r.sourceLp
  forward := r.reverse
  reverse := r.forward

theorem exists_actual_source_kernel_rectangle_at
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T ⊆ D.carrier)
    (x y : Space (m+1)) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
    ∃ r : ActualSourceKernelRectangle D Q T, x ∈ r.V ∧ y ∈ r.U := by
  dsimp only
  obtain ⟨V,U,hxV,hyU,hVc,hUc,hVT,hUT,hsep,K,hK,hKc,hKsym,hLp,hCol,hF,hR⟩ :=
    exists_fixed_matrix_inverse_kernel_rectangle D C hC hA T hT hTD x y hx hy hne
  refine ⟨{
    U := U, V := V, compactU := hUc, compactV := hVc,
    closureU := hUT, closureV := hVT,
    insideU := subset_closure.trans (hUT.trans hTD),
    insideV := subset_closure.trans (hVT.trans hTD),
    separated := hsep.symm, kernel := K, smooth := hK,
    compactKernel := hKc, symmetric := hKsym,
    sourceLp := hLp, reverseLp := ?_, forward := hF, reverse := hR }, hxV, hyU⟩
  intro x
  have heq : (fun y => K (x,y)) = (fun y => K (y,x)) :=
    funext (fun y => hKsym x y)
  rw [heq]
  exact hCol x

end WeightedCalderon.PhysicalExterior
