module
public import PhysicalChartWaveData
public import SourceExtension

/-! One actual compact physical chart cutoff realizes a prescribed compact
tangential amplitude EXACTLY, before every frequency/scale. The true compact
image of its support lies inside the actual chart source, and genuine smooth
separation constructs the cutoff. This is not a supplied wave/trace or
extension certificate. New Codex AI assembly; the
actual cutoff theorem retains its EllipticPDE/Mathlib attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.BoundaryRapid
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem exists_physical_chart_cutoff_wave_exact_amplitude (i : Fin A.N)
    (a : Space m → ℂ) (hca : HasCompactSupport a)
    (hsa : tsupport a ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ∃ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport ρ.toFun ⊆ (A.chart i).source ∧
      physicalChartWaveAmplitude i ρ.toFun a=a ∧
      ∀ (ξ : Space m) (h : ℝ) (y : Space m),
        y ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i →
        physicalChartComplexWave i ρ.toFun a ξ h
          (chartBoundaryParametrization (m := m) (Ω := Ω) i y)=complexBoundaryWave a ξ h y := by
  let Φ := chartBoundaryParametrization (m := m) (Ω := Ω) i
  let K := Φ '' tsupport a
  have hK : IsCompact K := hca.image (contDiff_chartBoundaryParametrization i).continuous
  have hKU : K ⊆ (A.chart i).source := by
    rintro x ⟨y,hy,rfl⟩
    exact (A.chart i).map_target (hsa hy)
  obtain ⟨r,V,hr,hrc,hrs,hV,hKV,hVU,hrone,hrrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K (A.chart i).source
      hK (A.chart i).open_source hKU
  let ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨r,hr,hrc,subset_univ _⟩
  have hamp : physicalChartWaveAmplitude i ρ.toFun a=a := by
    funext y
    by_cases hy : y ∈ tsupport a
    · have hone : r (Φ y)=1 := hrone (hKV (mem_image_of_mem Φ hy))
      change (r (Φ y) : ℂ)*a y=a y
      rw [hone]
      simp
    · have haz : a y=0 := image_eq_zero_of_notMem_tsupport hy
      simp [physicalChartWaveAmplitude,haz]
  refine ⟨ρ,hrs,hamp,?_⟩
  intro ξ h y hy
  rw [physicalChartComplexWave_pullback i ρ.toFun a ξ h y hy,hamp]

end WeightedCalderon.GreenSource
