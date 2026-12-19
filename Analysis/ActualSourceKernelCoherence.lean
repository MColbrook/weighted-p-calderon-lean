module
public import ActualSourceKernelRectangle
public import PhysicalKernelCoherence

/-! Genuine pointwise overlap coherence for the newly constructed arbitrary
matrix source rectangles. Reuses the existing generic physical inverse
kernel uniqueness proof (zero-extension composition, continuous reading
uniqueness and L2 Riesz uniqueness); no DJ-specific coefficient premise
is introduced. New adapter proofs: Codex AI.
The reused generic coherence proof is attributed in PhysicalKernelCoherence. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable {D : SmoothBoundedDomain (m+1)}
variable {Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))}
variable {T : Set (Space (m+1))}

theorem ActualSourceKernelRectangle.restricted_forward
    (r : ActualSourceKernelRectangle D Q T)
    (F : DerivLp (m+1) 2 (r.U : Set (Space (m+1)))) :
    ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ ∞ f (r.V : Set (Space (m+1))) ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM (restrictCLM r.V.isOpen.measurableSet r.insideV
          ((h10SubtypeL.comp Q)
            (sourceExtension (D.carrier : Set (Space (m+1)))
              (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F))) :
                Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => r.kernel (x,y) * F y)
        (SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))) ∧
        (∫ y, r.kernel (x,y) * F y ∂SobolevSpace.domainMeasure (m+1)
          (r.U : Set (Space (m+1)))) = f x := by
  obtain ⟨f,hf,hae,hread⟩ := r.forward F
  refine ⟨f,hf.contDiffOn,?_,fun x _ => ?_⟩
  · have hbase := restrictCLM_apply_ae r.V.isOpen.measurableSet r.insideV
      (Q (sourceExtension (D.carrier : Set (Space (m+1)))
        (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F)).val
          (baseIndex (m+1) 1)
    change f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))]
      (wkpBaseCoordinateCLM (restrictCLM r.V.isOpen.measurableSet r.insideV
        (Q (sourceExtension (D.carrier : Set (Space (m+1)))
          (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F)).val) :
            Space (m+1) → ℝ)
    exact Filter.EventuallyEq.trans hae hbase.symm
  · simpa only [mul_comm] using hread x

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem ActualSourceKernelRectangle.agree
    (r s : ActualSourceKernelRectangle D Q T) :
    EqOn r.kernel s.kernel
      (((r.V : Set (Space (m+1))) ∩ (s.V : Set (Space (m+1)))) ×ˢ
        ((r.U : Set (Space (m+1))) ∩ (s.U : Set (Space (m+1))))) :=
  @physical_inverse_kernels_agree m (D.carrier : Set (Space (m+1)))
    (h10SubtypeL.comp Q) r.U s.U r.V s.V
    r.U.isOpen s.U.isOpen r.V.isOpen s.V.isOpen
    r.insideU s.insideU r.insideV s.insideV r.kernel s.kernel
    r.smooth.continuous.continuousOn s.smooth.continuous.continuousOn
    (fun x _ => r.sourceLp x) (fun x _ => s.sourceLp x)
    r.restricted_forward s.restricted_forward

end WeightedCalderon.PhysicalExterior
