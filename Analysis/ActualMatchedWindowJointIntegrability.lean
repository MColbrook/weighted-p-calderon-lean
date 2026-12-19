module
public import ActualMatchedKernelWindow
public import MatrixKernelJointIntegrability
public import NativeSmoothEllipticityPointwise

/-! True JOINT local L1 including the diagonal for EVERY source-constructed
matched window. The native inverse has its proved pole/Fubini bound and
the actual residual is continuous on the full closed product.
No diagonal estimate, source positivity or integrability certificate is
assumed. Codex AI; Physical's actual native
joint-integrability and existing matched-window proof fields reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open Set MeasureTheory TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem ActualMatchedKernelWindow.joint_locallyIntegrable
    (D0 D : SmoothBoundedDomain (m+1))
    (C : MetricField (m+1)) (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (w : ActualMatchedKernelWindow D0 D C hC hA Q V) :
    LocallyIntegrableOn (actualMatchedKernelFunction D C hC hA w.residual)
      ((w.room : Set (Space (m+1)))×ˢ(w.room : Set (Space (m+1)))) volume := by
  have hp := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  have hS := matrixKernel_joint_locallyIntegrable D C hC hA hp
  have hSub : ((w.room : Set (Space (m+1)))×ˢ(w.room : Set (Space (m+1))))⊆
      ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1)))) :=
    fun z hz => ⟨w.inside hz.1,w.inside hz.2⟩
  have hR : ContinuousOn w.residual
      ((w.room : Set (Space (m+1)))×ˢ(w.room : Set (Space (m+1)))) :=
    w.residual_smooth.continuousOn.mono
      (fun z hz => ⟨subset_closure (w.inside hz.1),subset_closure (w.inside hz.2)⟩)
  exact (hS.mono_set hSub).add
    (hR.locallyIntegrableOn (w.room.isOpen.prod w.room.isOpen).measurableSet)

end WeightedCalderon.PhysicalExterior
