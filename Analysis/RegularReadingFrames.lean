module

public import BoundaryJoinedSource
public import SmoothRestrictionCompatibility

/-! Actual arbitrarily small regular H1 reading frames, and disjoint
frames around every pair of distinct points of the source Rstar domain.
Anchored reconstruction supplies the large reading; local compactness,
actual noncritical neighborhoods and genuine graph restriction supply
the smaller frame and positive band. No local-reading or separated-cover
certificate is an input. Fixed-background continuity remains explicit.
New topology/reading assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne

 theorem exists_local_reading_frame_in
    (O : Set (Space (m+1))) (hO : IsOpen O) (y : Space (m+1)) (hyR : y ∈ Rstar) (hyO : y ∈ O) :
    ∃ (δ : ℝ) (U : Set (Space (m+1))) (hU : IsOpen U),
      0 < δ ∧ y ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ Rstar ∩ O ∧
      (∀ z ∈ U, δ ≤ ‖a z‖) ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(U),
        ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D U hU φ := by
  obtain ⟨A,hA,hyA,_hAc,hAR,I,hi,_hbound⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne {y} isCompact_singleton (singleton_subset_iff.mpr hyR)
  have hyN : y ∈ regularNeighborhood D.carrier a :=
    exteriorAccessible_subset_regularNeighborhood D.carrier a
      (boundaryJoinedRegular_subset_exteriorAccessible D a haCont Γ hΓ hΓne hyR)
  obtain ⟨δ,hδ,B,hB,hyB,hband⟩ := exists_uniform_regular_band_neighborhood D.carrier a
    {y} isCompact_singleton (singleton_subset_iff.mpr hyN)
  obtain ⟨U,hU,hyU,hUG,hUc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    ((hA.inter hO).inter hB)
    (singleton_subset_iff.mpr ⟨⟨hyA (mem_singleton y),hyO⟩,hyB (mem_singleton y)⟩)
  have hUA : U ⊆ A := fun z hz => (hUG (subset_closure hz)).1.1
  have hUR : closure U ⊆ Rstar ∩ O := by
    intro z hz
    exact ⟨hAR (subset_closure (hUG hz).1.1),(hUG hz).1.2⟩
  refine ⟨δ,U,hU,hδ,hyU (mem_singleton y),hUc,hUR,?_,
    (restrictCLM hU.measurableSet hUA).comp I,?_⟩
  · intro z hz
    have hzΩ := (boundaryJoinedRegular_subset_regular D.carrier a Γ
      (hUR (subset_closure hz)).1).1
    exact hband z ⟨hzΩ,(hUG (subset_closure hz)).2⟩
  · intro φ
    change restrictCLM hU.measurableSet hUA (I (e φ)) = testRestriction D U hU φ
    rw [hi φ]
    exact testRestriction_restrict D A U hA hU hUA φ

 theorem exists_disjoint_regular_reading_frames
    (x y : Space (m+1)) (hx : x ∈ Rstar) (hy : y ∈ Rstar) (hne : x ≠ y) :
    ∃ (δU δV : ℝ) (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V),
      0 < δU ∧ 0 < δV ∧ y ∈ U ∧ x ∈ V ∧
      IsCompact (closure U) ∧ IsCompact (closure V) ∧
      closure U ⊆ Rstar ∧ closure V ⊆ Rstar ∧ Disjoint (closure U) (closure V) ∧
      (∀ z ∈ U, δU ≤ ‖a z‖) ∧ (∀ z ∈ V, δV ≤ ‖a z‖) ∧
      ∃ (I : (M).toSubmodule →L[ℝ] H¹(U)) (J : (M).toSubmodule →L[ℝ] H¹(V)),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D U hU φ) ∧
        (∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D V hV φ) := by
  obtain ⟨O,hyO,hO,P,hxP,hP,hsep⟩ := exists_open_nhds_disjoint_closure hne.symm
  obtain ⟨δU,U,hU,hδU,hyU,hUc,hURO,hbandU,I,hi⟩ :=
    exists_local_reading_frame_in D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne O hO y hy hyO
  obtain ⟨δV,V,hV,hδV,hxV,hVc,hVRP,hbandV,J,hj⟩ :=
    exists_local_reading_frame_in D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne P hP x hx hxP
  have hUV : Disjoint (closure U) (closure V) := hsep.mono
    (fun z hz => subset_closure (hURO hz).2) (fun z hz => subset_closure (hVRP hz).2)
  exact ⟨δU,δV,U,V,hU,hV,hδU,hδV,hyU,hxV,hUc,hVc,
    fun z hz => (hURO hz).1,fun z hz => (hVRP hz).1,hUV,hbandU,hbandV,I,J,hi,hj⟩

end WeightedCalderon.SuperquadraticSource
end
