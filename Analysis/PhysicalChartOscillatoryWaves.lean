module
public import SmoothChartBoundaryJacobian
public import LocalKernelWaves

/-! Genuine compact physical chart waves and their exact boundary pullback.
The phase is evaluated in the actual chart, and a real physical cutoff
keeps the whole test inside that chart source. The tangential amplitude
contains the actual pulled-back cutoff. No native manifold DirichletData,
wave trace, area density or boundary regularity certificate is supplied.
New assembly by Codex AI; reuses the attributed
PDEAtlas atlas/projection and previously checked Fourier-wave calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1 WeightedCalderon.BoundaryRapid
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def physicalChartComplexWave (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (m+1))) : ℂ :=
  (ρ x : ℂ) * complexBoundaryWave a ξ h (flatProjection ((A.chart i) x))

def physicalChartWaveAmplitude (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
  (ρ (chartBoundaryParametrization (m := m) (Ω := Ω) i y) : ℂ) * a y

theorem physicalChartComplexWave_contDiff (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i) x))
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ha : ContDiff ℝ ∞ a)
    (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    ContDiff ℝ ∞ (physicalChartComplexWave i ρ a ξ h) :=
  (Complex.ofRealCLM.contDiff.comp hρ).mul
    ((complexBoundaryWave_smooth a ha ξ h).comp
      ((flatProjectionContinuousLinearMap (n := m)).contDiff.comp he))

theorem physicalChartComplexWave_tsupport (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    tsupport (physicalChartComplexWave i ρ a ξ h) ⊆ tsupport ρ := by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [physicalChartComplexWave,hz])

theorem physicalChartComplexWave_hasCompactSupport (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hρ : HasCompactSupport ρ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    HasCompactSupport (physicalChartComplexWave i ρ a ξ h) :=
  hρ.of_isClosed_subset (isClosed_tsupport _) (physicalChartComplexWave_tsupport i ρ a ξ h)

theorem physicalChartWaveAmplitude_contDiff (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i).symm x))
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (physicalChartWaveAmplitude i ρ a) :=
  (Complex.ofRealCLM.contDiff.comp (hρ.comp
    (he.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff))).mul ha

theorem physicalChartWaveAmplitude_tsupport (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) :
    tsupport (physicalChartWaveAmplitude i ρ a) ⊆ tsupport a :=
  tsupport_mul_subset_right

theorem physicalChartWaveAmplitude_hasCompactSupport (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ha : HasCompactSupport a) :
    HasCompactSupport (physicalChartWaveAmplitude i ρ a) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (physicalChartWaveAmplitude_tsupport i ρ a)

theorem physicalChartComplexWave_pullback (i : Fin A.N)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    physicalChartComplexWave i ρ a ξ h
        (chartBoundaryParametrization (m := m) (Ω := Ω) i y) =
      complexBoundaryWave (physicalChartWaveAmplitude i ρ a) ξ h y := by
  have he : (A.chart i) (chartBoundaryParametrization (m := m) (Ω := Ω) i y) =
      flatEmbedding y := (A.chart i).right_inv hy
  simp only [physicalChartComplexWave,he,flatProjection_flatEmbedding,
    complexBoundaryWave,physicalChartWaveAmplitude]
  ring

end WeightedCalderon.GreenSource
