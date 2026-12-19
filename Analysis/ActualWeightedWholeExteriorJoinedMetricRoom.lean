module
public import ActualWeightedBoundaryJoinedMetricRoom
public import ActualExteriorComplementAccessible

/-! The whole attached exterior is retained in the genuine joined metric room.
Actual regular accessibility, not an auxiliary ambient nonzero set, is used.
No values of the original field outside the closed domain are restricted.
Codex AI; the accepted weighted metric gluing and
Root's actual exterior-anchor lemma are reused with their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set TopologicalSpace MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_weighted_whole_exterior_joined_metric_room
    {m : ℕ} {p : ℝ} (D Dhat : SmoothBoundedDomain (m+1))
    (O : Opens (Space (m+1))) (hn : 3 ≤ m+1) (hp : 1 < p)
    (hClosure : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))), a x ≠ 0)
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a
      (frontier (D.carrier : Set (Space (m+1))))))
    (N : Set (Space (m+1))) (hN : IsOpen N)
    (hΓN : frontier (D.carrier : Set (Space (m+1))) ⊆ N)
    (hON : (O : Set (Space (m+1))) ⊆ N)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hMatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N, ∀ i j,
      CalderonN.divergenceCoeff g x i j = LinearizedLocal.coefficient p γ a i j x) :
    ∃ (T : Set (Space (m+1))) (G : CalderonN.MetricField (m+1)),
      IsOpen T ∧ (O : Set (Space (m+1))) ⊆ T ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T ∧
      boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space (m+1)))) ⊆ T ∧
      T ⊆ Dhat.carrier ∧ T ⊆ exteriorAccessible D.carrier a ∧
      T ⊆ N ∪ boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space (m+1)))) ∧
      CalderonN.SmoothMetric T G ∧ EqOn G g N ∧
      EqOn G (linearizedMetric p γ a)
        (boundaryJoinedRegular D.carrier a
          (frontier (D.carrier : Set (Space (m+1))))) ∧
      ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ T, ∀ i j,
        CalderonN.divergenceCoeff G x i j = LinearizedLocal.coefficient p γ a i j x := by
  obtain ⟨_v,T0,G,_hv,_hva,_hT0,_hΓT0,hR0,_hTD0,_hTA0,_hTN0,_hNon0,
      hG0,hGN,hGR,_hField0,hInterior0⟩ :=
    exists_actual_weighted_boundary_joined_metric_room
      D Dhat hn hp hClosure γ a hγ ha hne haR N hN hΓN g hg hMatch
  let R := boundaryJoinedRegular D.carrier a
    (frontier (D.carrier : Set (Space (m+1))))
  have hR : IsOpen R := boundaryJoinedRegular_isOpen D a ha _
  have hRsub : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {x | a x ≠ 0} :=
    boundaryJoinedRegular_subset_regular _ _ _
  have hRA : R ⊆ exteriorAccessible D.carrier a :=
    boundaryJoinedRegular_subset_exteriorAccessible D a ha _ (subset_refl _) hne
  have hSmooth : CalderonN.SmoothMetric (N ∪ R) G := by
    refine ⟨?_,?_⟩
    · intro i j
      have hSN : ContDiffOn ℝ ∞ (fun x => G x i j) N :=
        ((hg.1 i j).mono (subset_univ N)).congr
          (fun x hx => congrArg (fun M : CalderonN.Mat (m+1) => M i j) (hGN hx))
      exact hSN.union_of_isOpen ((hG0.1 i j).mono hR0) hN hR
    · intro x hx
      rcases hx with hx|hx
      · rw [hGN hx]
        exact hg.2 x (mem_univ x)
      · exact hG0.2 x (hR0 hx)
  let T := ((N ∩ (Dhat.carrier : Set (Space (m+1)))) ∩
    exteriorAccessible D.carrier a) ∪ R
  have hT : IsOpen T :=
    ((hN.inter Dhat.carrier.isOpen).inter (exteriorAccessible_isOpen _ _)).union hR
  have hTN : T ⊆ N ∪ R := by
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl hx.1.1
    · exact Or.inr hx
  refine ⟨T,G,hT,?_,?_,subset_union_right,?_,?_,hTN,?_,hGN,hGR,?_⟩
  · intro x hx
    have hxExt : x ∈ (Dhat.carrier : Set (Space (m+1))) \
        closure (D.carrier : Set (Space (m+1))) := by
      simpa only [hExterior] using hx
    exact Or.inl ⟨⟨hON hx,hxExt.1⟩,
      complement_closure_subset_exteriorAccessible D.carrier a hxExt.2⟩
  · intro x hx
    exact Or.inl ⟨⟨hΓN hx,hClosure (frontier_subset_closure hx)⟩,
      boundary_mem_exteriorAccessible D a ha x hx (hne x hx)⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hx.1.2
    · exact hClosure (subset_closure (hRsub hx).1)
  · intro x hx
    rcases hx with hx|hx
    · exact hx.2
    · exact hRA hx
  · exact ⟨fun i j => (hSmooth.1 i j).mono hTN,
      fun x hx => hSmooth.2 x (hTN hx)⟩
  · intro x hx i j
    rcases hTN hx.2 with hxN|hxR
    · have hh := hMatch x ⟨hx.1,hxN⟩ i j
      simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hGN hxN] using! hh
    · exact hInterior0 x ⟨hx.1,hR0 hxR⟩ i j

end WeightedCalderon.PhysicalExterior
