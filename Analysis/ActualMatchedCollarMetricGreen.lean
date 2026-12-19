module
public import MetricTransportActualSource
public import MetricConductivitySmooth
/-! Actual metric-volume Green distribution for the EXACT physical Q.
The residual and whole-frontier room are constructed by the genuine
matched collar argument. BOTH metric variable laws and the TRUE
smooth Q(rho*f) readings follow, retaining the same hA/native inverse,
actual K, both density factors and full test integrability.
Codex AI; existing attributed physical
cutoff/Riesz kernels and native metric regularity are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def ActualMatchedCollarMetricGreenConclusions
    (D0 D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) : Prop :=
  let C := divergenceCoeff g
  let hC := smoothMetric_divergenceCoeff_global g hg
  let Kern := actualMatrixSourceKernel D C hC hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  let μD := SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
  ∃ (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Opens (Space (m+1))) (hND : N≤D.carrier),
    frontier (D0.carrier : Set (Space (m+1)))⊆N ∧
    (N : Set (Space (m+1)))⊆V ∧ EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))) ∧
    ∃ K : Space (m+1)×Space (m+1)→ℝ,
      ContDiffOn ℝ ∞ K
        (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y)=K (y,x)) ∧
      ContDiffOn ℝ ∞ (fun z => Kern z+K z)
        (regularOffDiagonal (N : Set (Space (m+1)))) ∧
      let T := metricDensityTransportDistribution N g hg
        (matchedSourceKernelDistribution D C hC hA K N)
      (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
        Integrable (fun z => Ψ z*
          ((chartVolume g z.1*chartVolume g z.2)*(Kern z+K z))) (μD.prod μD) ∧
        T Ψ=∫ z,Ψ z*((chartVolume g z.1*chartVolume g z.2)*(Kern z+K z)) ∂μD.prod μD) ∧
      MetricGreenActualSourceConclusions D g hg Q N T

theorem actual_matched_collar_green_metric_density
    (D0 D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1)))
    (hM : ActualMatchedCollarGreenConclusions D0 D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA Q V) :
    ActualMatchedCollarMetricGreenConclusions D0 D g hg hA Q V := by
  obtain ⟨ψ,N,hND,hΓN,hNV,hψN,K,hKs,hKsym,hRep,hSmooth,hFun,hSym,hFirst,hSecond,hRead⟩ := hM
  refine ⟨ψ,N,hND,hΓN,hNV,hψN,K,hKs,hKsym,hSmooth,?_,?_⟩
  · exact metricDensityTransportDistribution_function_reading N g hg
      (matchedSourceKernelDistribution D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA K N) _ _ hFun
  · exact metric_density_transport_preserves_actual_source D g hg Q N hND
      (matchedSourceKernelDistribution D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA K N) hFirst hSym hRead

theorem exists_actual_matched_whole_collar_metric_green
    (D0 D : SmoothBoundedDomain (m+1))
    (hClosure : closure (D0.carrier : Set (Space (m+1)))⊆D.carrier)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (hΓV : frontier (D0.carrier : Set (Space (m+1)))⊆V) :
    let A := w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator A) (R F)
        (cutoffH10 D.carrier.isOpen σ u)=0) →
    ActualMatchedCollarMetricGreenConclusions D0 D g hg hA Q V := by
  dsimp only
  intro hSymR hR
  exact actual_matched_collar_green_metric_density D0 D g hg hA Q V
    (exists_actual_matched_whole_collar_green D0 D hClosure (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA Q V hV hΓV hSymR hR)

end WeightedCalderon.PhysicalExterior
