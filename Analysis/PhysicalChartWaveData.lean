module
public import PhysicalSurfaceKernelWaves
public import PhysicalSmoothKernelForm
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction

/-! Actual compact tests and physical H1/2 data of the constructed chart
waves. The actual smooth kernel boundary form is rapidly vanishing on
their two real quadratic energies. Genuine smooth source geometry also
constructs one finite atlas before every kernel/wave/order.
No native DirichletData, supplied trace identity or desired energy/jet
certificate occurs. New Codex AI assembly; actual
PDEAtlas graph-atlas, physical trace and Fourier foundations retain their
attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def physicalChartRealWaveTest (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i) x))
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a)
    (ξ : Space m) (h : ℝ) (l : ℂ →L[ℝ] ℝ) :
    𝓓((⊤ : Opens (Space (m+1))),ℝ) :=
  ⟨fun x => l (physicalChartComplexWave i ρ.toFun a ξ h x),
    l.contDiff.comp (physicalChartComplexWave_contDiff i he ρ.toFun ρ.contDiff a ha ξ h),
    (physicalChartComplexWave_hasCompactSupport i ρ.toFun ρ.hasCompactSupport a ξ h).comp_left
      (map_zero l),subset_univ _⟩

theorem physicalChartRealWaveTest_tsupport (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i) x))
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a)
    (ξ : Space m) (h : ℝ) (l : ℂ →L[ℝ] ℝ) :
    tsupport (physicalChartRealWaveTest i he ρ a ha ξ h l).toFun ⊆ tsupport ρ.toFun := by
  apply closure_mono
  intro x hx hz
  change ρ x = 0 at hz
  exact hx (by simp [physicalChartRealWaveTest,physicalChartComplexWave,hz])

def physicalChartWaveDatum (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a)
    (ξ : Space m) (h : ℝ) (l : ℂ →L[ℝ] ℝ) : BoundaryData D 2 :=
  physicalFractionalTraceTwo D (compactBoundaryLift D
    (@physicalChartRealWaveTest m (D.carrier : Set (Space (m+1))) B i he ρ a ha ξ h l))

theorem physicalSmoothKernelBoundaryForm_chart_wave_rapid
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (hs : ContDiff ℝ ∞ (fun x => (B.chart i).symm x))
    (K : Space (m+1) × Space (m+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hsρ : tsupport ρ.toFun ⊆ (B.chart i).source)
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hsa : tsupport a ⊆ SobolevSpace.Trace.C1.chartBoundaryParameterDomain (m := m)
      (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := B) i)
    (ξ : Space m) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
      |physicalSmoothKernelBoundaryForm D K hK hKc
          (physicalChartWaveDatum D B i he ρ a ha ξ h Complex.reCLM)
          (physicalChartWaveDatum D B i he ρ a ha ξ h Complex.reCLM)+
        physicalSmoothKernelBoundaryForm D K hK hKc
          (physicalChartWaveDatum D B i he ρ a ha ξ h Complex.imCLM)
          (physicalChartWaveDatum D B i he ρ a ha ξ h Complex.imCLM)| ≤ C*h^N := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  obtain ⟨C,hC,hb⟩ := physical_surface_smoothing_wave_quadratic_rapid i he hs K hK
    ρ.toFun ρ.contDiff ρ.hasCompactSupport hsρ a ha hca hsa ξ hξ N
  have heq (h : ℝ) (l : ℂ →L[ℝ] ℝ) :
      physicalSmoothKernelBoundaryForm D K hK hKc
          (physicalChartWaveDatum D B i he ρ a ha ξ h l)
          (physicalChartWaveDatum D B i he ρ a ha ξ h l)=
        physicalSurfaceKernelQuadratic (Ω := (D.carrier : Set (Space (m+1)))) K
          (fun x => l (physicalChartComplexWave i ρ.toFun a ξ h x)) := by
    exact physicalSmoothKernelBoundaryForm_on_tests D K hK hKc
      (physicalChartRealWaveTest i he ρ a ha ξ h l) (physicalChartRealWaveTest i he ρ a ha ξ h l)
  refine ⟨C,hC,fun h hh => ?_⟩
  rw [heq h Complex.reCLM,heq h Complex.imCLM]
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply] using hb h hh

theorem exists_source_smooth_atlas_kernel_wave_rapid [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      ∀ (K : Space (m+1) × Space (m+1) → ℝ)
        (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
        (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        tsupport ρ.toFun ⊆ (B.chart i).source →
        ∀ (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a),HasCompactSupport a →
        tsupport a ⊆ SobolevSpace.Trace.C1.chartBoundaryParameterDomain (m := m)
          (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := B) i →
        ∀ (ξ : Space m),ξ ≠ 0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
          |physicalSmoothKernelBoundaryForm D K hK hKc
              (physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.reCLM)
              (physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.reCLM)+
            physicalSmoothKernelBoundaryForm D K hK hKc
              (physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.imCLM)
              (physicalChartWaveDatum D B i (he i) ρ a ha ξ h Complex.imCLM)| ≤ C*h^N := by
  obtain ⟨B,he,hs⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  refine ⟨B,he,hs,?_⟩
  intro K hK hKc i ρ hsρ a ha hca hsa ξ hξ N
  exact physicalSmoothKernelBoundaryForm_chart_wave_rapid D B i (he i) (hs i)
    K hK hKc ρ hsρ a ha hca hsa ξ hξ N

end WeightedCalderon.GreenSource
