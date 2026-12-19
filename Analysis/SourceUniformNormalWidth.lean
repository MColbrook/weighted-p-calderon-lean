module
public import CompactRestSliceInjectivity
public import SourceSharedNormalLocalInjectivity
public import SourceSharedBoundaryGeodesicFlow
import Mathlib.Tactic

/-! ONE actual uniform injective normal width on the entire source frontier.
The actual smooth physical flow is chosen before the boundary points. Actual
source IFT neighborhoods discharge local injectivity and side; compactness of
the TRUE frontier supplies one width for all pairs, all side tests and image
containment in any prescribed genuine open collar. Actual metric-unit bounds
also keep every velocity inside the same flow room. Smooth-atlas witnesses
are explicit here and constructed from the source in a separate wrapper.
No global injectivity, collar, normal matching or continuity certificate is
input. New Codex AI; attributed compact source/flow,
actual IFT and topology constructions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_source_uniform_shared_normal_width
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (U : Set (X (m+1))) (hU : IsOpen U) (hΓU : frontier (D.carrier : Set (X (m+1))) ⊆ U) :
    ∃ (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ),
      0 < r ∧ 0 < δ ∧
      GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r F ∧
      Continuous (sourceBoundarySharedNormalEndpoint (Ω := (D.carrier : Set (X (m+1)))) F g) ∧
      InjOn (sourceBoundarySharedNormalEndpoint (Ω := (D.carrier : Set (X (m+1)))) F g)
        ((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Icc (-δ) δ) ∧
      ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Icc (-δ) δ),
        sourceBoundarySharedNormalEndpoint F g q∈U ∧
        (sourceBoundarySharedNormalEndpoint F g q∈(D.carrier : Set (X (m+1))) ↔ 0 < q.2) ∧
        ‖q.2 • sourceBoundaryMetricNormal g q.1‖ < r := by
  let Ω : Set (X (m+1)) := D.carrier
  obtain ⟨r,F,δv,hr,hδv,hF,hVelocity⟩ := exists_source_shared_boundary_geodesic_height D g hg
  let E := sourceBoundarySharedNormalEndpoint (Ω := Ω) F g
  have hE : Continuous E := continuous_sourceBoundarySharedNormalEndpoint g hg he hs hF
  have hRest (x : frontier Ω) : E (x,0)=(x : X (m+1)) := sourceBoundarySharedNormalEndpoint_rest g hF x
  have hLocal := exists_source_shared_normal_local_injective_neighborhood g hg he hs hF hr
  have hΓ : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓ
  obtain ⟨δi,hδi,hInj⟩ := exists_uniform_injective_width_of_compact_rest_slice
    (fun x : frontier Ω => (x : X (m+1))) Subtype.val_injective E hE hRest (by
      intro x
      obtain ⟨N,hN,hxN,hNi,_⟩ := hLocal x
      exact ⟨N,hN,hxN,hNi⟩)
  let C : Set (frontier Ω × ℝ) := {q | E q∈Ω ↔ 0 < q.2}
  have hzC : (univ : Set (frontier Ω)) ×ˢ ({0} : Set ℝ) ⊆ interior C := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    have ht0 : t=0 := ht
    subst t
    obtain ⟨N,hN,hxN,_,hSide⟩ := hLocal x
    have hNC : N ⊆ C := hSide
    apply interior_mono hNC
    rwa [hN.interior_eq]
  obtain ⟨δs,hδs,hSideTube⟩ := exists_closedBall_of_compact_zeroSlice
    (isCompact_univ : IsCompact (univ : Set (frontier Ω))) isOpen_interior hzC
  have hzU : (univ : Set (frontier Ω)) ×ˢ ({0} : Set ℝ) ⊆ E ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    have ht0 : t=0 := ht
    subst t
    change E (x,0)∈U
    rw [hRest]
    exact hΓU x.property
  obtain ⟨δu,hδu,hUTube⟩ := exists_closedBall_of_compact_zeroSlice
    (isCompact_univ : IsCompact (univ : Set (frontier Ω))) (hU.preimage hE) hzU
  let δ : ℝ := min (δv/2) (min δi (min δs δu))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hδi (lt_min hδs hδu))
  have hδvle : δ ≤ δv/2 := min_le_left _ _
  have hδile : δ ≤ δi := (min_le_right _ _).trans (min_le_left _ _)
  have hδsle : δ ≤ δs := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδule : δ ≤ δu := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,F,δ,hr,hδ,hF,hE,?_,?_⟩
  · apply hInj.mono
    intro q hq
    exact ⟨mem_univ _,abs_le.mp ((abs_le.mpr hq.2).trans hδile)⟩
  · intro q hq
    have hqt : |q.2| ≤ δ := abs_le.mpr hq.2
    have hts : q.2∈closedBall (0 : ℝ) δs := by
      simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hqt.trans hδsle
    have htu : q.2∈closedBall (0 : ℝ) δu := by
      simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hqt.trans hδule
    have hSide : q∈C := interior_subset (hSideTube ⟨mem_univ _,hts⟩)
    refine ⟨hUTube ⟨mem_univ _,htu⟩,hSide,?_⟩
    exact hVelocity q.1 q.1.property (sourceBoundaryMetricNormal g q.1)
      (sourceBoundaryMetricNormal_unit g hg q.1) q.2
      (hqt.trans_lt (hδvle.trans_lt (half_lt_self hδv)))

end WeightedCalderon.GreenSource
