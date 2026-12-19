module
public import SmoothPhysicalAtlas
public import SourceExtension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Actual compact smooth physical lifts of coordinate Schwartz data.
One physical cutoff is constructed before all Schwartz inputs. The chart
right-inverse identity derives the exact pullback on the actual parameter
domain. No lifting or pullback certificate is assumed.
Codex AI; attributed smooth cutoff, area-chart and
Mathlib Schwartz smoothness results are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def chartTangentialCoordinate (i : Fin A.N) (y : Space (m+1)) : Space m :=
  flatProjection (A.chart i y)

theorem chartTangentialCoordinate_parametrization (i : Fin A.N)
    (v : Space m) (hv : v ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    chartTangentialCoordinate i
      (chartBoundaryParametrization (m := m) (Ω := Ω) i v) = v := by
  change flatProjection (A.chart i ((A.chart i).symm (flatEmbedding v))) = v
  rw [(A.chart i).right_inv hv,flatProjection_flatEmbedding]

def chartSchwartzPhysicalLift (i : Fin A.N) (κ : Space (m+1) → ℝ)
    (σ : Space m → ℝ) (u : 𝓢(Space m,ℂ)) (y : Space (m+1)) : ℂ :=
  (κ y : ℂ) * (σ (chartTangentialCoordinate i y) : ℂ) *
    u (chartTangentialCoordinate i y)

theorem exists_chartSchwartzPhysicalLift (i : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart i))
    (hs : ContDiff ℝ ∞ (A.chart i).symm)
    (σ : Space m → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσU : tsupport σ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ∃ κ : Space (m+1) → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ (A.chart i).source ∧
      ∀ u : 𝓢(Space m,ℂ),
        ContDiff ℝ ∞ (chartSchwartzPhysicalLift i κ σ u) ∧
        HasCompactSupport (chartSchwartzPhysicalLift i κ σ u) ∧
        tsupport (chartSchwartzPhysicalLift i κ σ u) ⊆ (A.chart i).source ∧
        ∀ v ∈ chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
          chartSchwartzPhysicalLift i κ σ u
            (chartBoundaryParametrization (m := m) (Ω := Ω) i v) =
              (σ v : ℂ) * u v := by
  let K := chartBoundaryParametrization (m := m) (Ω := Ω) i '' tsupport σ
  have hp := smooth_chartBoundaryParametrization i hs
  have hK : IsCompact K := hσc.image hp.continuous
  have hKU : K ⊆ (A.chart i).source := by
    rintro y ⟨v,hv,rfl⟩
    exact (A.chart i).map_target (hσU hv)
  obtain ⟨κ,V,hκ,hκc,hκsource,_,hKV,_,hκone,_⟩ :=
    Extension.exists_cutoff_one_near_compact K (A.chart i).source
      hK (A.chart i).open_source hKU
  refine ⟨κ,hκ,hκc,hκsource,fun u => ?_⟩
  have hcoord : ContDiff ℝ ∞ (chartTangentialCoordinate (Ω := Ω) i) :=
    (flatProjectionContinuousLinearMap (n := m)).contDiff.comp he
  have hκcomplex : ContDiff ℝ ∞ (fun y => (κ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hκ
  have hσcomplex : ContDiff ℝ ∞
      (fun y => (σ (chartTangentialCoordinate (Ω := Ω) i y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hσ.comp hcoord)
  have hB : ContDiff ℝ ∞ (chartSchwartzPhysicalLift i κ σ u) :=
    (hκcomplex.mul hσcomplex).mul ((u.smooth ⊤).comp hcoord)
  have hz : ∀ y ∉ tsupport κ, chartSchwartzPhysicalLift i κ σ u y = 0 := by
    intro y hy
    simp [chartSchwartzPhysicalLift,image_eq_zero_of_notMem_tsupport hy]
  have hBc := BoundaryRapid.hasCompactSupport_of_zero_off_compact
    (tsupport κ) hκc (chartSchwartzPhysicalLift i κ σ u) hz
  have hBs : tsupport (chartSchwartzPhysicalLift i κ σ u) ⊆ tsupport κ :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (hz y h)) (isClosed_tsupport _)
  refine ⟨hB,hBc,hBs.trans hκsource,?_⟩
  intro v hv
  have heq := chartTangentialCoordinate_parametrization i v hv
  by_cases hzero : σ v = 0
  · simp [chartSchwartzPhysicalLift,heq,hzero]
  · have hvK : chartBoundaryParametrization (m := m) (Ω := Ω) i v ∈ K :=
      ⟨v,subset_tsupport σ hzero,rfl⟩
    simp [chartSchwartzPhysicalLift,heq,hκone (hKV hvK)]

end WeightedCalderon.GreenSource
