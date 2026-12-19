module
public import ParametricPhysicalMetricTrial
public import NativeParametricMetricResidual
public import PhysicalMatrixLayerResidualTransfer

/-! The actual conductivity forcing of the constructed parametric physical
layer is exactly the local metric split residual times the physical metric
density. The chart covariance, normal block and conductivity metric identity
are applied to the actual test, including its real and imaginary parts.
No physical residual or forcing identity is supplied as a hypothesis.
Codex AI; attributed pinned scalar covariance and
native split-operator proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalParametricLayerTrial_matrix_forcing_on_chart
    (hn : 2 < n+1) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source)
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hG : SmoothMetric Ψ.source (pullbackMetric (conductivityMetricField A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (hK₀U : K₀⊆actualMetricLayerBase Ψ.source)
    (a : X n × X n → ℂ)
    (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase Ψ.source))
    (ha0 : ∀ q∉K₀,a q=0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (M : ℕ) (h : ℝ)
    (ν : X n) (φ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℂ))
    (hφ : φ.toFun=fun x =>
      physicalParametricLayerTrial
        (actualMetricParametricLayerCoefficients Ψ.open_source
          (pullbackMetric (conductivityMetricField A) Ψ) hG)
        Ψ a η (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x))
    (y : X n) (t : ℝ) (hz : signedLayerCoordinates (y,t)∈Ψ.source) :
    let g := pullbackMetric (conductivityMetricField A) Ψ
    let B := actualMetricParametricLayerCoefficients Ψ.open_source g hG
    let w := B.finiteWave a η
      (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (laplaceFirstCoeff g (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    (⟨matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.reCLM)
        (Ψ (signedLayerCoordinates (y,t))),
      matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.imCLM)
        (Ψ (signedLayerCoordinates (y,t)))⟩ : ℂ)=
      (chartVolume (conductivityMetricField A) (Ψ (signedLayerCoordinates (y,t))) : ℂ) *
        jointSplitOperator A' τ' b' w ((ν,y),t) := by
  let g := pullbackMetric (conductivityMetricField A) Ψ
  let B := actualMetricParametricLayerCoefficients Ψ.open_source g hG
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
  have hg := smoothMetric_conductivity A hA.1 hA.2
  have hgT : SmoothMetric Ψ.target (conductivityMetricField A) :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  have hRe := physicalComplexTrialComponent_laplace_chart Ψ hΨ hΨi
    (conductivityMetricField A) hgT φ (V ∘ signedLayerCoordinates.symm)
    hRead Complex.reCLM hz
  have hIm := physicalComplexTrialComponent_laplace_chart Ψ hΨ hΨi
    (conductivityMetricField A) hgT φ (V ∘ signedLayerCoordinates.symm)
    hRead Complex.imCLM hz
  have hSplit := complexSplitOperator_eq_neg_laplace Ψ.open_source hG hNorm hV y t hz
  dsimp only
  rw [matrixBoundaryForcing_eq_metric_negative_laplace hn A hA,
    matrixBoundaryForcing_eq_metric_negative_laplace hn A hA,hRe,hIm]
  rw [show (⟨chartVolume (conductivityMetricField A) (Ψ (signedLayerCoordinates (y,t))) *
      (-laplace g (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm)
        (signedLayerCoordinates (y,t))),
      chartVolume (conductivityMetricField A) (Ψ (signedLayerCoordinates (y,t))) *
      (-laplace g (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm)
        (signedLayerCoordinates (y,t)))⟩ : ℂ)=
      (chartVolume (conductivityMetricField A) (Ψ (signedLayerCoordinates (y,t))) : ℂ) *
      (⟨-laplace g (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm)
        (signedLayerCoordinates (y,t)),
        -laplace g (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm)
        (signedLayerCoordinates (y,t))⟩ : ℂ) by
    apply Complex.ext <;> simp]
  exact congrArg
    (fun z : ℂ => (chartVolume (conductivityMetricField A)
      (Ψ (signedLayerCoordinates (y,t))) : ℂ) * z) hSplit.symm

end WeightedCalderon.GreenSource
