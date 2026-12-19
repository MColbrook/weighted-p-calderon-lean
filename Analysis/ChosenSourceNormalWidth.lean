module
public import SourceUniformNormalWidth
/-! The actual chosen geodesic flow is RETAINED. Compact metric-unit bounds,
local IFT, true frontier compactness and open side rooms derive a uniform
closed injective strip for THAT SAME flow; it is never reselected.
Attributed adaptation of SourceSharedBoundaryGeodesicFlow and
SourceUniformNormalWidth, Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_source_metric_unit_height_for_given_radius {n : ℕ}
    (D : SmoothBoundedDomain n) (g : MetricField n) (hg : SmoothMetric univ g)
    (r : ℝ) (hr : 0<r) :
    ∃ δ : ℝ,0<δ ∧ ∀ x∈frontier (D.carrier : Set (Space n)),∀ v : Space n,
      metricPair g x v v=1 → ∀ t : ℝ,|t|<δ → ‖t • v‖<r := by
  have hΓ : IsCompact (frontier (D.carrier : Set (Space n))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨c,C,hc,_hC,hCompare⟩ := exists_uniform_metric_comparison hΓ
    (fun i j => (hg.1 i j).continuousOn.mono (subset_univ _))
    (fun x _ => hg.2 x (mem_univ x))
  let M : ℝ := 1+1/c
  have hM : 0<M := by dsimp only [M];positivity
  have hMc : c*M=c+1 := by dsimp only [M];field_simp [hc.ne']
  have hBound (x : Space n) (hx : x∈frontier (D.carrier : Set (Space n)))
      (v : Space n) (hv : metricPair g x v v=1) : ‖v‖≤M := by
    have hlo := (hCompare x hx v).1
    change c*‖v‖^2 ≤ metricPair g x v v at hlo
    rw [hv] at hlo
    by_contra! hn
    have hN : 1<‖v‖ := by
      have hi : 0<1/c := by positivity
      dsimp only [M] at hn
      linarith
    have hcN : c+1<c*‖v‖ := by
      have he := mul_lt_mul_of_pos_left hn hc
      rwa [hMc] at he
    have hPos : 0<c*‖v‖ := by linarith
    have he := mul_lt_mul_of_pos_left hN hPos
    simp only [mul_one] at he
    nlinarith only [hlo,hcN,he,hc]
  let δ : ℝ := r/(M+1)
  have hδ : 0<δ := by dsimp only [δ];positivity
  refine ⟨δ,hδ,?_⟩
  intro x hx v hv t ht
  have hV := hBound x hx v hv
  calc
    ‖t • v‖=|t| *‖v‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ |t| *(M+1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    _ < δ*(M+1) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = r := by dsimp only [δ];field_simp [show M+1≠0 by positivity]

variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_chosen_source_uniform_shared_normal_width
    (D : SmoothBoundedDomain (m+1))
    [A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1)))]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (r : ℝ) (F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (hr : 0<r)
    (hF : GeodesicFlowOn (fun _ => g)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r F)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    ∃ δ : ℝ,0<δ ∧
      Continuous (sourceBoundarySharedNormalEndpoint
        (Ω := (D.carrier : Set (X (m+1)))) F g) ∧
      InjOn (sourceBoundarySharedNormalEndpoint
        (Ω := (D.carrier : Set (X (m+1)))) F g)
        ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-δ) δ) ∧
      ∀ q∈((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIcc (-δ) δ),
        sourceBoundarySharedNormalEndpoint F g q∈U ∧
        (sourceBoundarySharedNormalEndpoint F g q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
        ‖q.2 • sourceBoundaryMetricNormal g q.1‖<r := by
  let Ω : Set (X (m+1)) := D.carrier
  obtain ⟨δv,hδv,hVelocity⟩ := exists_source_metric_unit_height_for_given_radius D g hg r hr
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
  refine ⟨δ,hδ,hE,?_,?_⟩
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
