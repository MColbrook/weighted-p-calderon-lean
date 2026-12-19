module
public import CompactExteriorSourceReadout
public import ActualMatchedCollarGreen
/-! Actual matched-kernel windows constructed from the genuine physical
source Green theorem. Every stored field is proved by that construction;
the record is not a caller certificate in the source factories.
Exact exterior graph responses determine the two ACTUAL kernels on
every common exterior room. Codex AI;
existing actual matrix/residual, LF tensor and L2 proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

def actualMatchedKernelFunction
    (D : SmoothBoundedDomain (m+1)) (C : MetricField (m+1))
    (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (K : E×E→ℝ) : E×E→ℝ :=
  fun z => actualMatrixSourceKernel D C hC hA
    (D.carrier : Set E) D.carrier.isOpen (subset_refl _) z+K z

structure ActualMatchedKernelWindow
    (D0 D : SmoothBoundedDomain (m+1)) (C : MetricField (m+1))
    (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (V : Set E) where
  room : Opens E
  inside : room≤D.carrier
  frontier_inside : frontier (D0.carrier : Set E)⊆room
  room_inside : (room : Set E)⊆V
  residual : E×E→ℝ
  residual_smooth : ContDiffOn ℝ ∞ residual
    (closure (D.carrier : Set E)×ˢclosure (D.carrier : Set E))
  residual_symm : ∀ x y,residual (x,y)=residual (y,x)
  regular : ContDiffOn ℝ ∞ (actualMatchedKernelFunction D C hC hA residual)
    (OffDiagonal (room : Set E))
  function_action : ∀ Ψ : 𝓓(nativeProductDomain room room,ℝ),
    Integrable (fun z => Ψ z*actualMatchedKernelFunction D C hC hA residual z)
      ((SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))) ∧
    matchedSourceKernelDistribution D C hC hA residual room Ψ=
      ∫ z,Ψ z*actualMatchedKernelFunction D C hC hA residual z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))
  symmetric : ∀ Ψ : 𝓓(nativeProductDomain room room,ℝ),
    matchedSourceKernelDistribution D C hC hA residual room Ψ=
      matchedSourceKernelDistribution D C hC hA residual room
        (nativeProductTestSwap room room Ψ)
  point_source : ∀ Ψ : 𝓓(nativeProductDomain room room,ℝ),
    matchedSourceKernelDistribution D C hC hA residual room
      (firstVariableMatrixOperatorCLM (Nat.succ_pos m) room room
        (fun i j x => C x i j) (fun i j => (hC.1 i j).mono (subset_univ _)) Ψ)=
      ∫ x,Ψ (x,x) ∂volume.restrict (room : Set E)
  tensor_source : ∀ φ f : SmoothTest room,
    matchedSourceKernelDistribution D C hC hA residual room
      (nativeTensorTest room room φ f)=
      ⟪compactTestSource D.carrier D.bounded
        ((TestFunction.monoCLM ℝ : 𝓓(room,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(room,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ

theorem exists_actual_matched_kernel_window_of_green
    (D0 D : SmoothBoundedDomain (m+1)) (C : MetricField (m+1))
    (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (V : Set E) (hM : ActualMatchedCollarGreenConclusions D0 D C hC hA Q V) :
    Nonempty (ActualMatchedKernelWindow D0 D C hC hA Q V) := by
  obtain ⟨ψ,N,hND,hΓN,hNV,hψN,K,hKs,hKsym,hRep,hSmooth,hFun,hSym,hFirst,hSecond,hRead⟩ := hM
  exact ⟨⟨N,hND,hΓN,hNV,K,hKs,hKsym,hSmooth,hFun,hSym,hFirst,hRead⟩⟩

theorem ActualMatchedKernelWindow.agree_exterior
    (D0 D : SmoothBoundedDomain (m+1))
    (C1 C2 : MetricField (m+1)) (hC1 : SmoothMetric univ C1) (hC2 : SmoothMetric univ C2)
    {α1 α2 : ℝ}
    (hA1 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C1 hC1 1)) α1)
    (hA2 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C2 hC2 1)) α2)
    (Q1 Q2 : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (V1 V2 : Set E)
    (w1 : ActualMatchedKernelWindow D0 D C1 hC1 hA1 Q1 V1)
    (w2 : ActualMatchedKernelWindow D0 D C2 hC2 hA2 Q2 V2)
    (O W : Opens E) (hOD : O≤D.carrier)
    (hW1 : W≤w1.room) (hW2 : W≤w2.room) (hWO : W≤O)
    (hGraph : ∀ F : DerivLp (m+1) 2 (W : Set E),
      restrictCLM O.isOpen.measurableSet hOD
        (Q1 (sourceExtension (D.carrier : Set E) (W : Set E) W.isOpen.measurableSet F)).val=
      restrictCLM O.isOpen.measurableSet hOD
        (Q2 (sourceExtension (D.carrier : Set E) (W : Set E) W.isOpen.measurableSet F)).val) :
    EqOn (actualMatchedKernelFunction D C1 hC1 hA1 w1.residual)
      (actualMatchedKernelFunction D C2 hC2 hA2 w2.residual)
      (OffDiagonal (W : Set E)) := by
  apply actual_kernels_equal_of_common_room_source_readouts D W (hW1.trans w1.inside) Q1 Q2
    ((matchedSourceKernelDistribution D C1 hC1 hA1 w1.residual w1.room).comp
      (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain w1.room w1.room,ℝ)))
    ((matchedSourceKernelDistribution D C2 hC2 hA2 w2.residual w2.room).comp
      (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain W W,ℝ) →L[ℝ] 𝓓(nativeProductDomain w2.room w2.room,ℝ)))
    _ _ (w1.regular.mono (fun z hz => ⟨hW1 hz.1,hW1 hz.2.1,hz.2.2⟩))
    (w2.regular.mono (fun z hz => ⟨hW2 hz.1,hW2 hz.2.1,hz.2.2⟩))
  · exact actual_kernel_function_action_restrict D w1.room W hW1
      _ _ (fun Ψ => (w1.function_action Ψ).2)
  · exact actual_kernel_function_action_restrict D w2.room W hW2
      _ _ (fun Ψ => (w2.function_action Ψ).2)
  · exact actual_tensor_source_readout_restrict D w1.room W w1.inside hW1 Q1
      _ w1.tensor_source
  · exact actual_tensor_source_readout_restrict D w2.room W w2.inside hW2 Q2
      _ w2.tensor_source
  · exact compact_source_ae_of_exterior_graph_response_eq D O W hOD hWO Q1 Q2 hGraph

end WeightedCalderon.PhysicalExterior
