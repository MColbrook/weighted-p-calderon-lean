module

public import RegularReadingFrames

/-! A genuine anchored H1 reading frame containing an arbitrary compact
source set in the full boundary-joined regular union, with its closure
inside any prescribed open neighborhood. It may meet multiple regular
components. The larger reading and one uniform positive band are actually
constructed; restriction gives the required separated small reading.
New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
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

 theorem exists_compact_reading_frame_in
    (K O : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (δ : ℝ) (U : Set (Space (m+1))) (hU : IsOpen U),
      0 < δ ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ Rstar ∩ O ∧
      (∀ z ∈ U, δ ≤ ‖a z‖) ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(U),
        ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D U hU φ := by
  obtain ⟨A,hA,hKA,_hAc,hAR,I,hi,_hbound⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
  have hKreg : K ⊆ regularNeighborhood D.carrier a := hKR.trans
    ((boundaryJoinedRegular_subset_exteriorAccessible D a haCont Γ hΓ hΓne).trans
      (exteriorAccessible_subset_regularNeighborhood D.carrier a))
  obtain ⟨δ,hδ,B,hB,hKB,hband⟩ := exists_uniform_regular_band_neighborhood D.carrier a K hK hKreg
  obtain ⟨U,hU,hKU,hUG,hUc⟩ := exists_open_between_and_isCompact_closure hK
    ((hA.inter hO).inter hB) (fun x hx => ⟨⟨hKA hx,hKO hx⟩,hKB hx⟩)
  have hUA : U ⊆ A := fun z hz => (hUG (subset_closure hz)).1.1
  have hUR : closure U ⊆ Rstar ∩ O := by
    intro z hz
    exact ⟨hAR (subset_closure (hUG hz).1.1),(hUG hz).1.2⟩
  refine ⟨δ,U,hU,hδ,hKU,hUc,hUR,?_,(restrictCLM hU.measurableSet hUA).comp I,?_⟩
  · intro z hz
    have hzΩ := (boundaryJoinedRegular_subset_regular D.carrier a Γ (hUR (subset_closure hz)).1).1
    exact hband z ⟨hzΩ,(hUG (subset_closure hz)).2⟩
  · intro φ
    change restrictCLM hU.measurableSet hUA (I (e φ)) = testRestriction D U hU φ
    rw [hi φ]
    exact testRestriction_restrict D A U hA hU hUA φ

end WeightedCalderon.SuperquadraticSource
end
