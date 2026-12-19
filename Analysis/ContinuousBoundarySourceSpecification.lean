module

public import ContinuousSuperquadraticGreenKernel
public import ContinuousBoundaryJoinedDataReadings
public import BoundarySourceObservationPairing

/-! Exact raw original-weight specification of the SAME canonical compact
source operator used by the actual Green kernel. Genuine smooth-test source
identity, uniqueness in the actual weighted form closure and all-form load
identity in EVERY true local H1 observation containing the source support.
All numerical/Lp data are constructed by actualContinuousSourceBounds before
boundary patch/support/source. No global H1 state or desired source identity.
Author: Codex AI; direct wrappers of independently
root-reviewed canonical source/load proofs by Codex AI. -/

@[expose] public section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.Accessibility
open scoped ENNReal ContDiff Distributions

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))

local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "γsmooth" => original_weight_smooth_on_boundaryJoined D γ a hγ Γ


open EllipticPdes
open scoped InnerProductSpace Sobolev Topology

local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable
  (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "e" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "Kern" => continuousSuperquadraticGreenKernel D hp γ a hγ haCont Γ hΓ hΓne haR

local notation "T" => continuousBoundarySourceOperator D hp γ a hγ haCont Γ hΓ hΓne

 theorem continuousBoundarySourceOperator_tested
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (φ : SmoothTest D.carrier) :
    ⟪T K hK hKR F,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier :=
  actualBoundarySourceOperator_tested D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne K hK hKR F hFK φ

 theorem continuousBoundarySourceOperator_unique
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (z : (M).toSubmodule)
    (hz : ∀ φ : SmoothTest D.carrier, ⟪z,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) :
    z = T K hK hKR F :=
  actualBoundarySourceOperator_unique D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne K hK hKR F hFK z hz

 theorem continuousBoundarySourceOperator_all_form_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K ⊆ V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule) :
    Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x) (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,z⟫_ℝ =
      ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier :=
  actualBoundarySourceOperator_all_form_observation D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne K hK hKR F hFK V hV hKV hVR I hi z

end WeightedCalderon.SuperquadraticSource
end
