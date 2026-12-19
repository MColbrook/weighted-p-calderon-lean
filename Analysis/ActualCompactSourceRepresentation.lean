module
public import ActualCompactSourceKernelRectangle
public import ActualPatchedSourceKernel
public import SupportedWindowIdentity

/-! The SAME coherently patched fixed matrix inverse kernel represents
EVERY rough L2 source with whole compact support away from a pole.
The whole source room is constructed, and true zero-extension,
restriction and supported-integral identities prove integrability.
Empty and disconnected compact supports are included.
Codex AI; actual support/measure algebra adapted
with attribution from PhysicalCompactRepresentation. -/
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
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actualPatchedSourceKernel_represents_supported_window
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1)))
    (cover : ∀ q ∈ regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle D Q T,q.1 ∈ r.V ∧ q.2 ∈ r.U)
    (r : ActualSourceKernelRectangle D Q T)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      y ∉ (r.U : Set (Space (m+1))) → F y=0) :
    ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))]
        (baseCoordCLM (Q F) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V,Integrable
        (fun y => F y*actualPatchedSourceKernel D Q T cover (x,y))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ y,F y*actualPatchedSourceKernel D Q T cover (x,y)
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=f x := by
  let FU := restrictDerivLp r.insideU F
  have hext := sourceExtension_restrict_of_support
    D.carrier (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet r.insideU F hF
  obtain ⟨f,hf,hae,hread⟩ :=
    actualPatchedSourceKernel_source_representation D Q T cover r FU
  rw [hext] at hae
  refine ⟨f,hf,hae,fun x hx => ?_⟩
  have heq : (fun y => FU y*actualPatchedSourceKernel D Q T cover (x,y)) =ᵐ[
      SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))]
      fun y => F y*actualPatchedSourceKernel D Q T cover (x,y) := by
    filter_upwards [restrictDerivLp_apply_ae r.insideU F] with y hy
    rw [hy]
  have hzero : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),y ∉ (r.U : Set (Space (m+1))) →
      F y*actualPatchedSourceKernel D Q T cover (x,y)=0 := by
    filter_upwards [hF] with y hy hyU
    rw [hy hyU,zero_mul]
  obtain ⟨hint,hintEq⟩ := supported_integral_from_window
    D.carrier (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet r.insideU
      (fun y => F y*actualPatchedSourceKernel D Q T cover (x,y))
        hzero ((hread x hx).1.congr heq)
  exact ⟨hint,hintEq.trans ((integral_congr_ae heq).symm.trans (hread x hx).2)⟩

theorem actualPatchedSourceKernel_represents_compact_source
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆D.carrier)
    (cover : ∀ q ∈ regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle D
        (matrixDirichletSource (Nat.succ_pos m) D.bounded
          (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA) T,
            q.1 ∈ r.V ∧ q.2 ∈ r.U)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKT : K⊆T)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      y ∉ K → F y=0)
    (x : Space (m+1)) (hx : x∈T) (hxK : x∉K) :
    let Q := matrixDirichletSource (Nat.succ_pos m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA
    ∃ V : Opens (Space (m+1)),x∈V ∧ (V : Set (Space (m+1)))⊆D.carrier ∧
      ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
          (baseCoordCLM (Q F) : Space (m+1) → ℝ) ∧
        Integrable (fun y => F y*actualPatchedSourceKernel D Q T cover (x,y))
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ y,F y*actualPatchedSourceKernel D Q T cover (x,y)
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=f x := by
  dsimp only
  obtain ⟨r,hKU,hxV⟩ := exists_actual_source_kernel_rectangle_for_compact
    D C hC hA T hT hTD K hK hKT x hx hxK
  have hFU : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),y ∉ (r.U : Set (Space (m+1))) → F y=0 := by
    filter_upwards [hF] with y hy hyU
    exact hy (fun hyK => hyU (hKU hyK))
  obtain ⟨f,hf,hae,hread⟩ := actualPatchedSourceKernel_represents_supported_window
    D _ T cover r F hFU
  exact ⟨r.V,hxV,r.insideV,f,hf,hae,(hread x hxV).1,(hread x hxV).2⟩

end WeightedCalderon.PhysicalExterior
