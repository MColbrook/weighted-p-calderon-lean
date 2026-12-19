module

public import BoundaryJoinedSmooth

/-! The canonical compact-source load pairing in EVERY genuine local H1
observation containing its compact source support. Dense-core overlap
uniqueness proves equality of the actual base representatives where the
source can be nonzero. No smoothness of the source/state, global H1 state,
common anchor or supplied load-pairing certificate is required.
Author: Codex AI. Reuses the attributed actual
source realization, dense observation overlap and Mathlib AE/integral
proofs. This is a new consequence; accepted imported sources are unchanged. -/
set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology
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

local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "data" => actualBoundarySourceRealization D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

 theorem actualBoundarySourceOperator_all_form_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K ⊆ V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule) :
    Integrable (fun x ↦ F x * wkpBaseCoordinateCLM (I z) x) (domainMeasure D.carrier) ∧
      ⟪T K hK hKR F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier := by
  let d := data K hK hKR
  have hpair := actualBoundarySourceOperator_all_form D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hF z
  have hobs := observation_base_agree_on_overlap D C hp hC γ a hγm hγnonneg hγC ha
    d.window V d.open_window hV d.observation I d.observation_test hi z
  have hVΩ : V ⊆ (D.carrier : Set (Space (m+1))) := hVR.trans
    ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  have hinterΩ : d.window ∩ V ⊆ (D.carrier : Set (Space (m+1))) :=
    inter_subset_right.trans hVΩ
  have hobs' : (wkpBaseCoordinateCLM (d.observation z) : Space (m+1) → ℝ)
      =ᵐ[(domainMeasure D.carrier).restrict (d.window ∩ V)]
        (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ) := by
    simpa only [domainMeasure,SobolevSpace.domainMeasure,
      Measure.restrict_restrict (d.open_window.inter hV).measurableSet,
      inter_eq_left.mpr hinterΩ] using hobs
  have hcond := (ae_restrict_iff' (d.open_window.inter hV).measurableSet).mp hobs'
  have hEq : (fun x ↦ F x * wkpBaseCoordinateCLM (d.observation z) x)
      =ᵐ[domainMeasure D.carrier] (fun x ↦ F x * wkpBaseCoordinateCLM (I z) x) := by
    filter_upwards [hcond,hF] with x hx hxF
    by_cases hxK : x ∈ K
    · rw [hx ⟨d.contains_support hxK,hKV hxK⟩]
    · rw [hxF hxK,zero_mul,zero_mul]
  exact ⟨hpair.1.congr hEq,hpair.2.trans (integral_congr_ae hEq)⟩

end WeightedCalderon.SuperquadraticSource
