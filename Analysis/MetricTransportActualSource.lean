module
public import NativeMetricSourceL2Reading
public import MetricGreenDensityReadout
public import ActualMatchedCollarGreen
/-! The metric density transport preserves the SAME physical source
operator Q. Genuine native metric elliptic regularity constructs its
smooth source potential, and actual L2 test injectivity identifies that
potential with Q(rho*f) on the actual local window. No caller-supplied
smooth state or replacement inverse is used. Codex AI
Codex AI; attributed native potentials and exact
physical matched-kernel source proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def MetricGreenActualSourceConclusions
    (D : SmoothBoundedDomain (m+1)) (g : MetricField (m+1))
    (hg : SmoothMetric univ g)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (N : Opens (Space (m+1))) (T : 𝓓'(nativeProductDomain N N,ℝ)) : Prop :=
  let hgN : SmoothMetric (N : Set (Space (m+1))) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  let op := nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) N N g hgN
  let weighted := localNativeTestMultiplier (Nat.succ_pos m) N (chartVolume g)
    ((contDiffOn_metric_volume hg).mono (subset_univ _))
  let inc : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ) := TestFunction.monoCLM ℝ
  (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
    T (op Ψ)=∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (N : Set (Space (m+1)))) ∧
  (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),T Ψ=T (nativeProductTestSwap N N Ψ)) ∧
  (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
    T (nativeProductTestSwap N N (op (nativeProductTestSwap N N Ψ)))=
      ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (N : Set (Space (m+1)))) ∧
  (∀ φ f : SmoothTest N,T (nativeTensorTest N N φ f)=
    ⟪compactTestSource D.carrier D.bounded (inc (weighted φ)),
      baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc (weighted f))))⟫_ℝ) ∧
  ∀ f : SmoothTest N,∃ u : Space (m+1)→ℝ,
    ContDiffOn ℝ ∞ u (N : Set (Space (m+1))) ∧
    u =ᵐ[volume.restrict (N : Set (Space (m+1)))]
      (baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc (weighted f)))) :
        Space (m+1)→ℝ) ∧
    ∀ x∈(N : Set (Space (m+1))),-laplace g u x=f x

theorem metric_density_transport_preserves_actual_source
    (D : SmoothBoundedDomain (m+1)) (g : MetricField (m+1))
    (hg : SmoothMetric univ g)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (N : Opens (Space (m+1))) (hND : N≤D.carrier)
    (T : 𝓓'(nativeProductDomain N N,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T (firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N
        (fun i j x => divergenceCoeff g x i j)
        (contDiffOn_divergenceCoeff
          (show SmoothMetric (N : Set (Space (m+1))) g from
            ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩)) Ψ)=
        ∫ x,Ψ (x,x) ∂volume.restrict (N : Set (Space (m+1))))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),T Ψ=T (nativeProductTestSwap N N Ψ))
    (hRead : ∀ φ f : SmoothTest N,
      T (nativeTensorTest N N φ f)=
        ⟪compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
          baseCoordCLM (Q (compactTestSource D.carrier D.bounded
            ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ) :
    MetricGreenActualSourceConclusions D g hg Q N
      (metricDensityTransportDistribution N g hg T) := by
  let hgN : SmoothMetric (N : Set (Space (m+1))) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  let Tg := metricDensityTransportDistribution N g hg T
  let weighted := localNativeTestMultiplier (Nat.succ_pos m) N (chartVolume g)
    ((contDiffOn_metric_volume hg).mono (subset_univ _))
  let inc : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ) := TestFunction.monoCLM ℝ
  have hTg := metricDensityTransportDistribution_first_variable
    (Nat.succ_pos m) N g hg hgN T hT
  have hReadg : ∀ φ f : SmoothTest N,Tg (nativeTensorTest N N φ f)=
      ⟪compactTestSource D.carrier D.bounded (inc (weighted φ)),
        baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc (weighted f))))⟫_ℝ := by
    intro φ f
    rw [metricDensityTransportDistribution_tensor]
    exact hRead (weighted φ) (weighted f)
  refine ⟨hTg,metricDensityTransportDistribution_swap N g hg T hSym,
    metricDensityTransportDistribution_second_variable (Nat.succ_pos m) N g hg hgN T hT hSym,
    hReadg,?_⟩
  intro f
  let u := nativeMetricGreenSourcePotential (Nat.succ_pos m) N g hgN Tg hTg f
  refine ⟨u,nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) N g hgN Tg hTg f,?_,
    nativeMetricGreenSourcePotential_poisson (Nat.succ_pos m) N g hgN Tg hTg f⟩
  exact native_metric_source_ae_of_exact_L2_readout (Nat.succ_pos m)
    D.carrier N D.bounded hND g hg hgN Tg hTg f
    (baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc (weighted f)))))
    (fun φ => hReadg φ f)

end WeightedCalderon.PhysicalExterior
