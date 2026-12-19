module
public import PhysicalChartSchwartzLift

/-! A genuine compact real physical test for every compact smooth coordinate
output test. Its support lies in the actual chart source and its boundary
value is exactly the original coordinate test. The cutoff is CONSTRUCTED
using the real compact image of the support. Codex AI; attributed actual
chart, smooth cutoff and support proofs from PhysicalChartSchwartzLift reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (Space (n+1))}
variable [A : Boundary.C1ExtensionAtlas (n+1) Ω]

theorem exists_chartCompactPhysicalTest (j : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart j)) (hs : ContDiff ℝ ∞ (A.chart j).symm)
    (ρ : Space n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρV : tsupport ρ⊆chartBoundaryParameterDomain (m := n) (Ω := Ω) j) :
    ∃ χ : 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ),
      tsupport χ.toFun⊆(A.chart j).source ∧
      ∀ y∈chartBoundaryParameterDomain (m := n) (Ω := Ω) j,
        χ.toFun (chartBoundaryParametrization (m := n) (Ω := Ω) j y)=ρ y := by
  let K := chartBoundaryParametrization (m := n) (Ω := Ω) j '' tsupport ρ
  have hp := smooth_chartBoundaryParametrization j hs
  have hK : IsCompact K := hρc.image hp.continuous
  have hKU : K⊆(A.chart j).source := by
    rintro x ⟨y,hy,rfl⟩
    exact (A.chart j).map_target (hρV hy)
  obtain ⟨κ,U,hκ,hκc,hκs,_hU,hKU',_hUs,hκone,_hκb⟩ :=
    Extension.exists_cutoff_one_near_compact K (A.chart j).source
      hK (A.chart j).open_source hKU
  let χf := fun x : Space (n+1) => κ x*ρ (chartTangentialCoordinate (Ω := Ω) j x)
  have hcoord : ContDiff ℝ ∞ (chartTangentialCoordinate (Ω := Ω) j) :=
    (flatProjectionContinuousLinearMap (n := n)).contDiff.comp he
  have hχ : ContDiff ℝ ∞ χf := hκ.mul (hρ.comp hcoord)
  have hχs : tsupport χf⊆tsupport κ := tsupport_mul_subset_left
  have hχc : HasCompactSupport χf :=
    hκc.of_isClosed_subset (isClosed_tsupport χf) hχs
  let χ : 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ) :=
    ⟨χf,hχ,hχc,subset_univ _⟩
  refine ⟨χ,hχs.trans hκs,?_⟩
  intro y hy
  change κ (chartBoundaryParametrization (m := n) (Ω := Ω) j y)*
    ρ (chartTangentialCoordinate j (chartBoundaryParametrization (m := n) (Ω := Ω) j y))=ρ y
  rw [chartTangentialCoordinate_parametrization j y hy]
  by_cases hz : ρ y=0
  · rw [hz,mul_zero]
  · have hyK : chartBoundaryParametrization (m := n) (Ω := Ω) j y∈K :=
      ⟨y,subset_tsupport ρ hz,rfl⟩
    rw [hκone (hKU' hyK),one_mul]

end WeightedCalderon.GreenSource
