module

public import BoundaryJoinedSmooth

/-! True same-support reciprocity for actual L2 sources and their already
constructed regular readings. The source operator is the selected actual
Riesz operator, not an operator hypothesis. Its actual all-form integral
and true local reading identities prove integrability and symmetry on the
whole physical domain. No smoothness or global H1 representative is needed
for this pairing step; `actualBoundarySource_exists_smooth_reading` supplies
the displayed reading identities for genuine smooth source data.
Author: Codex AI; earlier actual source/gluing and
Mathlib L2/Riesz attributions retained. -/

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

 theorem actualBoundarySource_pairing_with_reading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F G : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (w : Space (m+1) → ℝ)
    (hw : ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
      ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
        w =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (T K hK hKR G)) : Space (m+1) → ℝ)) :
    Integrable (fun x ↦ F x * w x) (domainMeasure D.carrier) ∧
      (∫ x, F x * w x ∂domainMeasure D.carrier) = ⟪T K hK hKR F,T K hK hKR G⟫_ℝ := by
  let d := data K hK hKR
  have hpair := actualBoundarySourceOperator_all_form D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK (T K hK hKR G)
  have hVR : d.window ⊆ Rstar := fun x hx ↦ d.closure_regular (subset_closure hx)
  have hVΩ : d.window ⊆ (D.carrier : Set (Space (m+1))) := hVR.trans
    ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
  have hr := hw d.window d.open_window hVR d.observation d.observation_test
  have hr' : w =ᵐ[(domainMeasure D.carrier).restrict d.window]
      (wkpBaseCoordinateCLM (d.observation (T K hK hKR G)) : Space (m+1) → ℝ) := by
    simpa only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict d.open_window.measurableSet,
      inter_eq_left.mpr hVΩ] using hr
  have hcond := (ae_restrict_iff' d.open_window.measurableSet).mp hr'
  have hEq : (fun x ↦ F x * wkpBaseCoordinateCLM (d.observation (T K hK hKR G)) x)
      =ᵐ[domainMeasure D.carrier] (fun x ↦ F x * w x) := by
    filter_upwards [hcond,hFK] with x hx hxF
    by_cases hxV : x ∈ d.window
    · rw [hx hxV]
    · have hzero : F x = 0 := hxF (fun hxK ↦ hxV (d.contains_support hxK))
      rw [hzero,zero_mul,zero_mul]
  exact ⟨hpair.1.congr hEq,(integral_congr_ae hEq).symm.trans hpair.2.symm⟩

 theorem actualBoundarySource_reading_reciprocity
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F G : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hGK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → G x = 0)
    (v w : Space (m+1) → ℝ)
    (hv : ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
      ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
        v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ))
    (hw : ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
      ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) →
        w =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (T K hK hKR G)) : Space (m+1) → ℝ)) :
    Integrable (fun x ↦ v x * G x) (domainMeasure D.carrier) ∧
    Integrable (fun x ↦ F x * w x) (domainMeasure D.carrier) ∧
      (∫ x, v x * G x ∂domainMeasure D.carrier) =
        ∫ x, F x * w x ∂domainMeasure D.carrier := by
  have h1 := actualBoundarySource_pairing_with_reading D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F G hFK w hw
  have h2 := actualBoundarySource_pairing_with_reading D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR G F hGK v hv
  have hswap : (fun x ↦ G x * v x) = fun x ↦ v x * G x := funext (fun x ↦ mul_comm _ _)
  refine ⟨by simpa only [hswap] using h2.1,h1.1,?_⟩
  rw [← hswap,h2.2,real_inner_comm,h1.2]

end WeightedCalderon.SuperquadraticSource
