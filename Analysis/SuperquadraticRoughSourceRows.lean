module

public import SuperquadraticRoughSourcePotential

/-! Actual rough-source row integrability on the ENTIRE boundary-joined
regular union, outside a genuine volume-null set. A constructed countable
compact-interior cover glues the checked compact-window integrability.
No integral at every pole or rough-source row L2 estimate is asserted.
Author: Codex AI; actual compact cutoffs/rows and pinned
Mathlib Lindelof/measure-restriction APIs are reused with attribution. -/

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
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "reading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "smooth" => actualCompactBoundaryReading_smooth D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "reciprocity" => actualCompactBoundaryReading_integral_reciprocity D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenKernel_source_rows_integrable_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict Rstar,
      Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier) := by
  classical
  have hcovering (q : Rstar) :
      ∃ U : Set (Space (m+1)), IsOpen U ∧ (q : Space (m+1)) ∈ U ∧
        closure U ⊆ Rstar ∧ IsCompact (closure U) := by
    obtain ⟨U,hU,hqU,hUR,hUc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hR
        (singleton_subset_iff.mpr q.property)
    exact ⟨U,hU,hqU (mem_singleton q.val),hUR,hUc⟩
  choose U hU hqU hUR hUc using hcovering
  have hcov : Rstar ⊆ ⋃ q : Rstar, U q := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hqU ⟨x,hx⟩⟩
  obtain ⟨s,hs,hscov⟩ :=
    (HereditarilyLindelofSpace.isLindelof Rstar).elim_countable_subcover U hU hcov
  apply ae_restrict_of_ae_restrict_of_subset hscov
  apply (ae_restrict_biUnion_iff U hs
    (fun x => Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier))).mpr
  intro q _hq
  exact ae_restrict_of_ae_restrict_of_subset subset_closure
    (actualSuperquadraticGreenKernel_source_rows_integrable_on_compact_ae
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      K hK hKR F hFK (closure (U q)) (hUc q) (hUR q))

end WeightedCalderon.SuperquadraticSource
end
