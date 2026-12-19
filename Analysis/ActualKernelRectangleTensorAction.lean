module
public import ActualSourceKernelRectangle
public import CompactExteriorSourceReadout
public import NativeSmoothKernelTensor
/-! The LF distribution of a genuine fixed-Q rectangle has the exact tensor
action of that SAME Q. All compact native source extensions and scalar AE
readings are used explicitly. This identifies reconstructed rectangles with
the already selected measured Green distribution, without choosing a new Q.
Codex AI; actual rectangle/Riesz readouts, native
smooth tensor Fubini and compact-test L2 pairings reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_source_kernel_rectangle_tensor_action
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (X (m+1))))
    (R : Set (X (m+1))) (r : ActualSourceKernelRectangle D Q R)
    (φ : SmoothTest r.V) (f : SmoothTest r.U) :
    Distribution.ofFun (nativeProductDomain r.V r.U) r.kernel
      (volume.restrict (nativeProductDomain r.V r.U : Set (X (m+1)×X (m+1)))) ⊤
      (nativeTensorTest r.V r.U φ f)=
      ⟪compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.V,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ := by
  let F := compactTestSource r.U (D.bounded.subset r.insideU) f
  obtain ⟨u,hu,hRead,hRow⟩ := r.forward F
  rw [sourceExtension_actual_compact_test D.carrier r.U D.bounded r.insideU] at hRead
  have hRowGlobal (x : X (m+1)) : (∫ y,r.kernel (x,y)*f y)=u x := by
    calc
      _ = ∫ y,f y*r.kernel (x,y) := by
        apply integral_congr_ae
        exact .of_forall (fun _ => mul_comm _ _)
      _ = ∫ y,f y*r.kernel (x,y) ∂volume.restrict (r.U : Set (X (m+1))) := by
        simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
          native_compact_test_pairing_restrict r.U ⊤ le_top (fun y => r.kernel (x,y)) f
      _ = ∫ y,F y*r.kernel (x,y) ∂volume.restrict (r.U : Set (X (m+1))) := by
        apply integral_congr_ae
        exact (compactTestSource_ae r.U (D.bounded.subset r.insideU) f).mono
          (fun y hy => congrArg (fun t => t*r.kernel (x,y)) hy.symm)
      _ = _ := (hRow x).2
  rw [native_smooth_kernel_tensor_action r.V r.U r.kernel r.smooth.contDiffOn]
  calc
    _ = ∫ x,φ x*u x := by
      apply integral_congr_ae
      exact .of_forall (fun x => congrArg (fun t => φ x*t) (hRowGlobal x))
    _ = ∫ x,φ x*u x ∂volume.restrict (r.V : Set (X (m+1))) := by
      simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
        native_compact_test_pairing_restrict r.V ⊤ le_top u φ
    _ = ∫ x,φ x*baseCoordCLM (Q (compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(r.U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f))) x
        ∂volume.restrict (r.V : Set (X (m+1))) := by
      apply integral_congr_ae
      exact hRead.mono (fun x hx => congrArg (fun t => φ x*t) hx)
    _ = _ := (compactTestSource_inner_on_subdomain D.carrier r.V D.bounded
      r.insideV φ _).symm

end WeightedCalderon.PhysicalExterior
