module
public import SourceFirstNormalCoordinates
public import SmoothTotalChartGerms
public import OriginalBoundaryNormal

/-! Genuine source normal charts can be chosen with smooth TOTAL map germs
without changing the actual metric block, physical side or local inverse.
A global diffeomorphism is neither asserted nor required. The accepted
smooth-total singleton-germ factory is reused with attribution (Codex AI
boundary_regularity; OpenAICalderon compact smooth extension and Mathlib).
New metric-preserving/source-only composition: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

theorem exists_smooth_total_normal_metric_chart_germ
    (Ω : Set (Space (m+1)))
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (g : MetricField (m+1)) (hG : SmoothMetric Ψ.source (pullbackMetric g Ψ))
    (hN : HasNormalMetricBlock (0 : Fin (m+1)) (pullbackMetric g Ψ) Ψ.source)
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    (q : Space (m+1)) (hq : q∈Ψ.source) :
    ∃ E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
      q∈E.source ∧ E q=Ψ q ∧ E.source⊆Ψ.source ∧ E.target⊆Ψ.target ∧
      Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      SmoothMetric E.source (pullbackMetric g E) ∧
      HasNormalMetricBlock (0 : Fin (m+1)) (pullbackMetric g E) E.source ∧
      (∀ z∈E.source,E z∈Ω ↔ 0<z 0) ∧
      (∀ z∈E.source,(fun w => E w)=ᶠ[nhds z](fun w => Ψ w)) ∧
      ∀ x∈E.target,(fun w => E.symm w)=ᶠ[nhds x](fun w => Ψ.symm w) := by
  obtain ⟨E,hqE,hEq,hEs,hEt,hBs,hBt,hE,hEi,hFE,hIE⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_smooth_total_chart_germ_near_point
      Ψ hΨ hΨi q hq
  have hMetric : EqOn (pullbackMetric g E) (pullbackMetric g Ψ) E.source := by
    intro z hz
    have hVal := (hFE z hz).self_of_nhds
    have hD := ((hFE z hz).fderiv (𝕜 := ℝ)).self_of_nhds
    simp only [pullbackMetric,coordinateJacobian,hD,hVal]
  have hGE : SmoothMetric E.source (pullbackMetric g E) := by
    refine ⟨fun i j => ((hG.1 i j).mono hEs).congr (fun z hz => ?_),fun z hz => ?_⟩
    · exact congrFun (congrFun (hMetric hz) i) j
    · rw [hMetric hz]
      exact hG.2 z (hEs hz)
  have hNE : HasNormalMetricBlock (0 : Fin (m+1)) (pullbackMetric g E) E.source := by
    intro z hz j
    rw [hMetric hz]
    exact hN z (hEs hz) j
  refine ⟨E,hqE,hEq,hEs,hEt,hBs,hBt,hE,hEi,hGE,hNE,?_,hFE,hIE⟩
  intro z hz
  have hVal : E z=Ψ z := (hFE z hz).self_of_nhds
  rw [hVal]
  exact hSide z (hEs hz)

theorem exists_source_smooth_total_first_normal_chart
    (D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (P : Space (m+1)) (hPb : P∈frontier (D.carrier : Set (Space (m+1)))) :
    ∃ E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
      P∈E.target ∧ Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      SmoothMetric E.source (pullbackMetric g E) ∧
      HasNormalMetricBlock (0 : Fin (m+1)) (pullbackMetric g E) E.source ∧
      (∀ z∈E.source,E z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) := by
  obtain ⟨B,he,hs,hCover,hCoords⟩ := exists_source_first_normal_coordinates D
  obtain ⟨i,hi⟩ := hCover P hPb
  obtain ⟨Ψ,hq,hP,hPT,hT,hΨ,hΨi,hG,hN,hSide,hFace⟩ := hCoords i P hi hPb g hg
  obtain ⟨E,hqE,hEq,hEs,hEt,hBs,hBt,hE,hEi,hGE,hNE,hSideE,hFE,hIE⟩ :=
    exists_smooth_total_normal_metric_chart_germ (D.carrier : Set (Space (m+1)))
      Ψ hΨ hΨi g hG hN hSide _ hq
  refine ⟨E,?_,hBs,hBt,hE,hEi,hGE,hNE,hSideE⟩
  rw [←hP,←hEq]
  exact E.map_source hqE

end WeightedCalderon.GreenSource
