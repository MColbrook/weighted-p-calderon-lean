module
public import ParametricPhysicalMetricTrial
public import ActualMatrixTrialChartReadout
public import NormalDriftSplitOperator
public import NativeNormalDriftParametricResidual
public import PhysicalMatrixLayerResidualTransfer
public import PhysicalComplexMatrixResidual
/-! True original matrix forcing of the computed normal-drift layer in every dimension. Codex AI; genuine pinned trial and split calculus reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalParametricNormalDriftTrial_matrix_forcing_on_chart
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨi : ContDiff ℝ ∞ Ψ.symm)
    (hG : SmoothMetric Ψ.source (pullbackMetric (matrixPrincipalMetric A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) Ψ) Ψ.source)
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (hK₀U : K₀⊆actualMetricLayerBase Ψ.source)
    (a : X n × X n → ℂ)
    (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase Ψ.source))
    (ha0 : ∀ q∉K₀,a q=0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (M : ℕ) (h : ℝ)
    (ν : X n) (φ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℂ))
    (hφ : φ.toFun=fun x =>
      physicalParametricLayerTrial
        (actualNormalDriftParametricLayerCoefficients Ψ.open_source
          (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
          (matrixChartFirstCoefficient A Ψ)
          (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG))
        Ψ a η (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x))
    (y : X n) (t : ℝ) (hz : signedLayerCoordinates (y,t)∈Ψ.source) :
    let g := pullbackMetric (matrixPrincipalMetric A) Ψ
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source g hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let w := B.finiteWave a η
      (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*matrixChartFirstCoefficient A Ψ (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (matrixChartFirstCoefficient A Ψ (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    (⟨matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.reCLM)
        (Ψ (signedLayerCoordinates (y,t))),
      matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.imCLM)
        (Ψ (signedLayerCoordinates (y,t)))⟩ : ℂ)=
      jointSplitOperator A' τ' b' w ((ν,y),t) := by
  let g := pullbackMetric (matrixPrincipalMetric A) Ψ
  let d := matrixChartFirstCoefficient A Ψ
  let hd := matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source g hG d hd
  let phase := ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)
  let w := B.finiteWave a η phase M h
  let V : X n × ℝ → ℂ := fun z => w ((ν,z.1),z.2)
  have hw : ContDiff ℝ ∞ w :=
    B.finiteWave_joint_contDiff (actualMetricLayerBase_open Ψ.open_source)
      hK₀ hK₀U a ha ha0 η hη
      (ParametricLayerCoefficients.planePhase_contDiff contDiff_id) M h
  have hV : ContDiff ℝ ∞ V :=
    hw.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hRead : EqOn (φ.toFun ∘ Ψ) (V ∘ signedLayerCoordinates.symm) Ψ.source := by
    intro z hz'
    change φ.toFun (Ψ z)=_
    rw [hφ]
    exact physicalParametricLayerTrial_on_chart B Ψ a η phase M h ν hz'
  have hRe := physicalComplexTrialComponent_matrix_chart A hA Ψ hΨ hΨi
    φ (V ∘ signedLayerCoordinates.symm) hRead Complex.reCLM hz
  have hIm := physicalComplexTrialComponent_matrix_chart A hA Ψ hΨ hΨi
    φ (V ∘ signedLayerCoordinates.symm) hRead Complex.imCLM hz
  have hSplit := complexSplitOperator_eq_negative_drifted_laplace
    Ψ.open_source g hG hNorm
      (pullbackFirstOrderField Ψ (matrixMetricExtraDrift A)) V hV y t hz
  dsimp only
  rw [matrixBoundaryForcing_eq_negativeLop,matrixBoundaryForcing_eq_negativeLop,
    hRe,hIm]
  simpa only [d,matrixChartFirstCoefficient,g,jointSplitOperator,V,w,phase,B,Complex.ofReal_add] using! hSplit.symm

end WeightedCalderon.GreenSource
