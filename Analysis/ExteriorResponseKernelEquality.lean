module
public import ActualKernelTensorUniqueness
public import NativeMetricSourceL2Reading
/-! Compact source responses on the actual common exterior room
determine the kernels at EVERY distinct point pair. Actual test
inclusions preserve source functions; genuine L2 pairings depend only
on the observation-room AE values. No Green equality, pole evaluation,
or replacement source operator is assumed. Codex AI
Codex AI; prior actual LF tensor and L2 readout proofs
are reused with their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity CalderonN
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

private theorem actual_native_test_inclusion_chain
    (W N Ω : Opens E) (hWN : W≤N) (hNΩ : N≤Ω) (φ : SmoothTest W) :
    (TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(Ω,ℝ))
      ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(N,ℝ)) φ)=
    (TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) φ := by
  ext x
  rw [native_test_inclusion_apply hNΩ,native_test_inclusion_apply hWN,
    native_test_inclusion_apply (hWN.trans hNΩ)]

theorem actual_tensor_source_readout_restrict
    (D : SmoothBoundedDomain (m+1)) (N W : Opens E)
    (hND : N≤D.carrier) (hWN : W≤N)
    (Q : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (T : 𝓓'(nativeProductDomain N N,ℝ))
    (hRead : ∀ φ f : SmoothTest N,T (nativeTensorTest N N φ f)=
      ⟪compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ)
    (φ f : SmoothTest W) :
    (T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)))
      (nativeTensorTest W W φ f)=
      ⟪compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ := by
  change T ((TestFunction.monoCLM ℝ :
    𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))
      (nativeTensorTest W W φ f))=_
  rw [nativeTensorTest_inclusion W N hWN,hRead,
    actual_native_test_inclusion_chain W N D.carrier hWN hND φ,
    actual_native_test_inclusion_chain W N D.carrier hWN hND f]

theorem actual_kernel_function_action_restrict
    (D : SmoothBoundedDomain (m+1)) (N W : Opens E) (hWN : W≤N)
    (T : 𝓓'(nativeProductDomain N N,ℝ)) (H : E×E→ℝ)
    (hRead : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=∫ z,Ψ z*H z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (Ψ : 𝓓(nativeProductDomain W W,ℝ)) :
    (T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))) Ψ=
      ∫ z,Ψ z*H z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)) := by
  change T ((TestFunction.monoCLM ℝ :
    𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ)=_
  rw [hRead]
  apply integral_congr_ae
  filter_upwards with z
  rw [native_test_inclusion_apply (nativeProductDomain_mono hWN) Ψ]

theorem actual_kernels_equal_of_common_room_source_readouts
    (D : SmoothBoundedDomain (m+1)) (W : Opens E) (hWD : W≤D.carrier)
    (Q1 Q2 : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (T1 T2 : 𝓓'(nativeProductDomain W W,ℝ)) (H1 H2 : E×E→ℝ)
    (hH1 : ContDiffOn ℝ ∞ H1 (OffDiagonal (W : Set E)))
    (hH2 : ContDiffOn ℝ ∞ H2 (OffDiagonal (W : Set E)))
    (hRep1 : ∀ Ψ : 𝓓(nativeProductDomain W W,ℝ),
      T1 Ψ=∫ z,Ψ z*H1 z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (hRep2 : ∀ Ψ : 𝓓(nativeProductDomain W W,ℝ),
      T2 Ψ=∫ z,Ψ z*H2 z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (hRead1 : ∀ φ f : SmoothTest W,T1 (nativeTensorTest W W φ f)=
      ⟪compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q1 (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ)
    (hRead2 : ∀ φ f : SmoothTest W,T2 (nativeTensorTest W W φ f)=
      ⟪compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q2 (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ)
    (hQ : ∀ f : SmoothTest W,
      (baseCoordCLM (Q1 (compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f))) : E→ℝ)
      =ᵐ[volume.restrict (W : Set E)]
      (baseCoordCLM (Q2 (compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(W,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f))) : E→ℝ)) :
    EqOn H1 H2 (OffDiagonal (W : Set E)) := by
  apply actual_product_kernels_equal_of_tensor_readings D W hWD T1 T2 H1 H2
    hH1 hH2 hRep1 hRep2
  intro φ f
  rw [hRead1,hRead2,compactTestSource_inner_on_subdomain D.carrier W D.bounded hWD,
    compactTestSource_inner_on_subdomain D.carrier W D.bounded hWD]
  apply integral_congr_ae
  filter_upwards [hQ f] with x hx
  rw [hx]

end WeightedCalderon.PhysicalExterior
