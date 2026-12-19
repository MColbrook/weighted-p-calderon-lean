module

public import BoundaryJoinedSource
public import RegularTestSources

/-! A selected ACTUAL compact-source operator on the full boundary-joined
regular union. The data below are constructed from the proved
`exists_boundaryJoined_source_operator`, never supplied as a theorem
hypothesis. The true weighted completion, actual local H1 observation,
all-form Riesz integral, compact weak equation and uniqueness are retained.
The selection is canonical on K-supported data by the actual uniqueness
proof; no claim about unrelated sources outside K is made. Several regular
components and several boundary components are allowed; no common exterior
anchor or global H1 representative is assumed.
Author: Codex AI. Reuses the actual anchored-union
source construction of Codex AI and its attributed
Mathlib/PDEAtlas Hilbert, density, restriction and geometric foundations. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ

/-- This is constructed output bookkeeping, not a supplied reconstruction
certificate. Public solution statements below take only the original data. -/
structure BoundarySourceRealization (K : Set (Space (m+1))) where
  window : Set (Space (m+1))
  open_window : IsOpen window
  contains_support : K ⊆ window
  closure_regular : closure window ⊆ Rstar
  observation : (M).toSubmodule →L[ℝ] H¹(window)
  observation_test : ∀ φ : SmoothTest D.carrier,
    observation (e φ) = testRestriction D window open_window φ
  operator : Source →L[ℝ] (M).toSubmodule
  equation : ∀ F : Source, (∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0) →
    (∀ z : (M).toSubmodule,
      Integrable (fun x ↦ F x * wkpBaseCoordinateCLM (observation z) x) (domainMeasure D.carrier) ∧
      ⟪operator F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM (observation z) x ∂domainMeasure D.carrier) ∧
    (∀ φ : SmoothTest D.carrier, ⟪operator F,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
    ∀ r : (M).toSubmodule,
      (∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) →
        r = operator F

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem boundarySourceRealization_nonempty
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    Nonempty (BoundarySourceRealization D C hp hC γ a hγm hγnonneg hγC ha Γ K) := by
  obtain ⟨V,hV,hKV,hVR,I,hi,T,hT⟩ :=
    exists_boundaryJoined_source_operator D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
  exact ⟨⟨V,hV,hKV,hVR,I,hi,T,hT⟩⟩

/-- Chosen only after the actual source realization has been proved to exist. -/
 def actualBoundarySourceRealization
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    BoundarySourceRealization D C hp hC γ a hγm hγnonneg hγC ha Γ K :=
  Classical.choice (boundarySourceRealization_nonempty D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR)

/-- The selected actual bounded compact-source operator; no operator input. -/
 def actualBoundarySourceOperator
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    Source →L[ℝ] (M).toSubmodule :=
  (actualBoundarySourceRealization D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR).operator

local notation "data" => actualBoundarySourceRealization D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

 theorem actualBoundarySourceOperator_tested
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (φ : SmoothTest D.carrier) :
    ⟪T K hK hKR F,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier :=
  ((data K hK hKR).equation F hF).2.1 φ

 theorem actualBoundarySourceOperator_unique
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (r : (M).toSubmodule)
    (hr : ∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) :
    r = T K hK hKR F :=
  ((data K hK hKR).equation F hF).2.2 r hr

 theorem actualBoundarySourceOperator_all_form
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (z : (M).toSubmodule) :
    Integrable (fun x ↦ F x * wkpBaseCoordinateCLM ((data K hK hKR).observation z) x)
      (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM ((data K hK hKR).observation z) x
      ∂domainMeasure D.carrier :=
  ((data K hK hKR).equation F hF).1 z

end WeightedCalderon.SuperquadraticSource
