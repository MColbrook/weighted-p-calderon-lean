module
public import PhysicalChartKernelIntegral
public import PhysicalChartOscillatoryWaves

/-! Rapid decay of the literal physical surface kernel form on actual
compact chart waves. The physical surface density is the true Hausdorff
Jacobian, and its smoothness and both change-of-variables steps are proved.
The two real wave parts are retained. No native DirichletData, assumed
wave trace, energy expansion, metric jets or smoothing operator certificate
is used. New assembly by Codex AI, reusing the
attributed area and genuine Fourier/compact-kernel proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.Trace.C1 WeightedCalderon.BoundaryRapid
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def physicalSurfaceKernelQuadratic
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) : ℝ :=
  ∫ x,f x * (∫ y,f y * K (x,y) ∂surfaceMeasure Ω) ∂surfaceMeasure Ω

def physicalChartKernel (i : Fin A.N)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  chartBoundaryJacobian (m := m) (Ω := Ω) i q.1 *
    chartBoundaryJacobian (m := m) (Ω := Ω) i q.2 *
      K (chartBoundaryParametrization (m := m) (Ω := Ω) i q.1,
        chartBoundaryParametrization (m := m) (Ω := Ω) i q.2)

theorem physicalChartKernel_contDiffOn (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i).symm x))
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (physicalChartKernel i K)
      (chartBoundaryParameterDomain (m := m) (Ω := Ω) i ×ˢ
        chartBoundaryParameterDomain (m := m) (Ω := Ω) i) := by
  have hJ := smoothOn_chartBoundaryJacobian i he
  have hp : ContDiff ℝ ∞ (chartBoundaryParametrization (m := m) (Ω := Ω) i) :=
    he.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  exact ((hJ.comp contDiff_fst.contDiffOn (fun _ h => h.1)).mul
    (hJ.comp contDiff_snd.contDiffOn (fun _ h => h.2))).mul
    (hK.comp ((hp.comp contDiff_fst).prodMk (hp.comp contDiff_snd))).contDiffOn

theorem chart_real_kernel_quadratic_eq_restrict
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hz : ∀ x ∉ U,f x=0) :
    realKernelQuadratic K f=∫ x in U,∫ y in U,K (x,y)*f y*f x := by
  change (∫ x,∫ y,K (x,y)*f y*f x)=_
  calc
    _ = ∫ x in U,∫ y,K (x,y)*f y*f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [hz y hy])).symm

theorem physical_chart_wave_quadratic_eq_parameter (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i) x))
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : Continuous K)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hsρ : tsupport ρ ⊆ (A.chart i).source)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ha : ContDiff ℝ ∞ a)
    (hsa : tsupport a ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i)
    (ξ : EuclideanSpace ℝ (Fin m)) (h : ℝ) (l : ℂ →L[ℝ] ℝ) :
    physicalSurfaceKernelQuadratic (Ω := Ω) K
        (fun x => l (physicalChartComplexWave i ρ a ξ h x)) =
      realKernelQuadratic (physicalChartKernel i K)
        (fun y => l (complexBoundaryWave (physicalChartWaveAmplitude i ρ a) ξ h y)) := by
  let f := fun x => l (physicalChartComplexWave i ρ a ξ h x)
  have hf : Continuous f := l.continuous.comp
    (physicalChartComplexWave_contDiff i he ρ hρ a ha ξ h).continuous
  have hc : HasCompactSupport f :=
    (physicalChartComplexWave_hasCompactSupport i ρ hcρ a ξ h).comp_left (map_zero l)
  have hs : tsupport f ⊆ (A.chart i).source := by
    apply Subset.trans _ hsρ
    apply closure_mono
    intro x hx hz
    exact hx (by simp [f,physicalChartComplexWave,hz])
  have hp := (physical_chart_kernel_integral i K hK f f hf hf hc hc hs hs).2
  have hz (y : EuclideanSpace ℝ (Fin m))
      (hy : y ∉ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
      l (complexBoundaryWave (physicalChartWaveAmplitude i ρ a) ξ h y)=0 := by
    have hz : a y=0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hsa h))
    simp [complexBoundaryWave,physicalChartWaveAmplitude,hz]
  rw [chart_real_kernel_quadratic_eq_restrict _ _ _ hz]
  change (∫ x,f x * (∫ y,f y*K (x,y) ∂surfaceMeasure Ω) ∂surfaceMeasure Ω)=_
  rw [hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_chartBoundaryParameterDomain i).measurableSet] with u hu
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_chartBoundaryParameterDomain i).measurableSet] with v hv
  dsimp only [f,physicalChartKernel]
  rw [physicalChartComplexWave_pullback i ρ a ξ h u hu,
    physicalChartComplexWave_pullback i ρ a ξ h v hv]

theorem physical_surface_smoothing_wave_quadratic_rapid (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun x => (A.chart i) x))
    (hs : ContDiff ℝ ∞ (fun x => (A.chart i).symm x))
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : ContDiff ℝ ∞ K)
    (ρ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hsρ : tsupport ρ ⊆ (A.chart i).source)
    (a : EuclideanSpace ℝ (Fin m) → ℂ) (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hsa : tsupport a ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i)
    (ξ : EuclideanSpace ℝ (Fin m)) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
      |physicalSurfaceKernelQuadratic (Ω := Ω) K
          (fun x => (physicalChartComplexWave i ρ a ξ h x).re)+
        physicalSurfaceKernelQuadratic (Ω := Ω) K
          (fun x => (physicalChartComplexWave i ρ a ξ h x).im)| ≤ C*h^N := by
  obtain ⟨C,hC,hb⟩ := local_real_smoothing_wave_quadratic_rapid
    (chartBoundaryParameterDomain (m := m) (Ω := Ω) i) (tsupport a)
    (isOpen_chartBoundaryParameterDomain i) hca hsa (physicalChartKernel i K)
    (physicalChartKernel_contDiffOn i hs K hK) (physicalChartWaveAmplitude i ρ a)
    (physicalChartWaveAmplitude_contDiff i hs ρ hρ a ha).contDiffOn
    (fun y hy => by simp [physicalChartWaveAmplitude,image_eq_zero_of_notMem_tsupport hy]) ξ hξ N
  refine ⟨C,hC,fun h hh => ?_⟩
  have hr := physical_chart_wave_quadratic_eq_parameter i he K hK.continuous ρ hρ hcρ hsρ a ha hsa ξ h Complex.reCLM
  have hi := physical_chart_wave_quadratic_eq_parameter i he K hK.continuous ρ hρ hcρ hsρ a ha hsa ξ h Complex.imCLM
  simp only [Complex.reCLM_apply] at hr
  simp only [Complex.imCLM_apply] at hi
  rw [hr,hi]
  exact hb h hh

end WeightedCalderon.GreenSource
