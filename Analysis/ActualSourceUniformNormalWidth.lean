module
public import SourceUniformNormalWidth

/-! Genuine source-only selection of the smooth atlas and one uniform
injective physical normal strip. All atlas smoothness witnesses, the actual
physical geodesic flow and the positive width are constructed from the true
smooth bounded source and globally smooth SPD metric. The original open
collar is arbitrary and may contain the entire frontier. No flow, continuity,
local injectivity, uniform width or normal-matching certificate is an input.
This constructs a continuous injective closed strip with the true physical
side; an open smooth global collar realization remains a further step.
New Codex AI; attributed pinned graph-atlas, compact
metric comparison, actual geodesic flow, IFT and topology are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_uniform_shared_normal_width
    (D : SmoothBoundedDomain (m+1)) (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U : Set (X (m+1))) (hU : IsOpen U) (hΓU : frontier (D.carrier : Set (X (m+1))) ⊆ U) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ),
      0 < r ∧ 0 < δ ∧
      GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r F ∧
      Continuous (@sourceBoundarySharedNormalEndpoint (m+1) inferInstance
        (D.carrier : Set (X (m+1))) B F g) ∧
      InjOn (@sourceBoundarySharedNormalEndpoint (m+1) inferInstance
        (D.carrier : Set (X (m+1))) B F g)
        ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Icc (-δ) δ) ∧
      ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Icc (-δ) δ),
        @sourceBoundarySharedNormalEndpoint (m+1) inferInstance
          (D.carrier : Set (X (m+1))) B F g q∈U ∧
        (@sourceBoundarySharedNormalEndpoint (m+1) inferInstance
          (D.carrier : Set (X (m+1))) B F g q∈(D.carrier : Set (X (m+1))) ↔ 0 < q.2) ∧
        ‖q.2 • @sourceBoundaryMetricNormal (m+1) inferInstance
          (D.carrier : Set (X (m+1))) B g q.1‖ < r := by
  obtain ⟨B,he,hs⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  let : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := B
  obtain ⟨r,F,δ,hr,hδ,hF,hE,hI,hAll⟩ :=
    exists_source_uniform_shared_normal_width D he hs g hg U hU hΓU
  exact ⟨B,he,hs,r,F,δ,hr,hδ,hF,hE,hI,hAll⟩

end WeightedCalderon.GreenSource
