module
public import ActualMatchedKernelWindow
public import MetricKernelActualOffDiagonalReading
public import MetricGreenDensityReadout
public import MetricConductivitySmooth
/-! Actual native metric laws on any smaller signed room of the
constructed matched window. Genuine inclusion commutes with the full
matrix test operator and swap; compact diagonal support changes the
domain of integration. Both metric densities are retained in the
actual off-diagonal reading. No GreenGerm, positivity or column-trace
certificate is supplied. Codex AI; actual LF
restriction, metric transport and matched-source proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_matrix_point_source_on_subroom
    (N S : Opens E) (hSN : S≤N)
    (C : MetricField (m+1)) (hCN : SmoothMetric (N : Set E) C)
    (hCS : SmoothMetric (S : Set E) C)
    (T : 𝓓'(nativeProductDomain N N,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T (firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N
        (fun i j x => C x i j) hCN.1 Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (N : Set E))
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    (T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)))
      (firstVariableMatrixOperatorCLM (Nat.succ_pos m) S S
        (fun i j x => C x i j) hCS.1 Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (S : Set E) := by
  change T ((TestFunction.monoCLM ℝ :
    𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))
      (firstVariableMatrixOperatorCLM (Nat.succ_pos m) S S
        (fun i j x => C x i j) hCS.1 Ψ))=_
  rw [← firstVariableMatrixOperatorCLM_inclusion (Nat.succ_pos m) S N hSN
    (fun i j x => C x i j) hCS.1 hCN.1 Ψ,hT]
  have hInc := native_test_inclusion_apply (nativeProductDomain_mono hSN) Ψ
  simp only [hInc]
  simpa only [mul_one] using native_product_diagonal_pairing_restrict S N hSN (fun _ => 1) Ψ

theorem actual_symmetric_distribution_on_subroom
    (N S : Opens E) (hSN : S≤N)
    (T : 𝓓'(nativeProductDomain N N,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=T (nativeProductTestSwap N N Ψ))
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    (T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))) Ψ=
    (T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)))
        (nativeProductTestSwap S S Ψ) := by
  change T ((TestFunction.monoCLM ℝ :
    𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ)=_
  rw [hT,nativeProductTestSwap_inclusion S N hSN]
  rfl

theorem ActualMatchedKernelWindow.metric_native_on_subroom
    (D0 D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ}
    (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set E) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set E))
    (V : Set E)
    (w : ActualMatchedKernelWindow D0 D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA Q V)
    (S : Opens E) (hSw : S≤w.room) :
    let H:=actualMatchedKernelFunction D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA w.residual
    let T0:=(matchedSourceKernelDistribution D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA w.residual w.room).comp
        (TestFunction.monoCLM ℝ :
          𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain w.room w.room,ℝ))
    let T:=metricDensityTransportDistribution S g hg T0
    let hgS : SmoothMetric (S : Set E) g :=
      ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hgS Ψ)=
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ=T (nativeProductTestSwap S S Ψ)) ∧
    ContDiffOn ℝ ∞ H (OffDiagonal (S : Set E)) ∧
    T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E×E => chartVolume g z.1*H z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤ := by
  dsimp only
  let hC:=smoothMetric_divergenceCoeff_global g hg
  let hgS : SmoothMetric (S : Set E) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  let hCN : SmoothMetric (w.room : Set E) (divergenceCoeff g):=
    ⟨fun i j => (hC.1 i j).mono (subset_univ _),fun x _ => hC.2 x (mem_univ x)⟩
  let hCS : SmoothMetric (S : Set E) (divergenceCoeff g):=
    ⟨fun i j => (hC.1 i j).mono (subset_univ _),fun x _ => hC.2 x (mem_univ x)⟩
  let T0:=(matchedSourceKernelDistribution D (divergenceCoeff g) hC hA w.residual w.room).comp
    (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain w.room w.room,ℝ))
  let H:=actualMatchedKernelFunction D (divergenceCoeff g) hC hA w.residual
  have hFirst : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T0 (firstVariableMatrixOperatorCLM (Nat.succ_pos m) S S
        (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hgS) Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (S : Set E) := by
    intro Ψ
    exact actual_matrix_point_source_on_subroom w.room S hSw (divergenceCoeff g)
      hCN hCS _ w.point_source Ψ
  have hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T0 Ψ=T0 (nativeProductTestSwap S S Ψ) :=
    actual_symmetric_distribution_on_subroom w.room S hSw _ w.symmetric
  have hReg : ContDiffOn ℝ ∞ H (OffDiagonal (S : Set E)):=
    w.regular.mono (fun z hz => ⟨hSw hz.1,hSw hz.2.1,hz.2.2⟩)
  refine ⟨metricDensityTransportDistribution_first_variable (Nat.succ_pos m) S g hg hgS T0 hFirst,
    metricDensityTransportDistribution_swap S g hg T0 hSym,hReg,?_⟩
  apply metric_kernel_offDiagonal_reading_of_actual_function_action D S (hSw.trans w.inside)
    g hgS _ H hReg
  intro Ψ
  have hRep : ∀ Φ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z => Φ z*H z)
        ((SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))) ∧
      T0 Φ=∫ z,Φ z*H z ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)) := by
    intro Φ
    have hh:=w.function_action ((TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain S S,ℝ) →L[ℝ] 𝓓(nativeProductDomain w.room w.room,ℝ)) Φ)
    have hInc:=funext (native_test_inclusion_apply (nativeProductDomain_mono hSw) Φ)
    simpa only [hInc,H,T0,ContinuousLinearMap.comp_apply] using hh
  simpa only [mul_assoc] using
    (metricDensityTransportDistribution_function_reading S g hg T0 H _ hRep Ψ).2

end WeightedCalderon.PhysicalExterior
