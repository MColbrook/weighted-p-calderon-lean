module

public import ContinuousSuperquadraticGreenKernel
public import ContinuousSuperquadraticRoughSource
public import SuperquadraticRoughSourcePairing
public import SuperquadraticRoughSourceRows

/-! Raw original-weight all-regular-union rough-source integrability and
exact variational kernel pairing. Arbitrary compact L2 source supports may
overlap. The same numerical selector and actual source operator as the raw
kernel are used; no global H1 state, smooth source or desired pairing is an
input. Rough-data integrals are asserted almost everywhere, not at every
pole. Fixed background continuity/smoothness remain explicit.
Author: Codex AI; actual source/load interfaces by
Codex AI and attributed pinned integration APIs reused. -/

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

local notation "potential" => continuousSuperquadraticKernelSourcePotential D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "T" => continuousBoundarySourceOperator D hp γ a hγ haCont Γ hΓ hΓne

 theorem continuousSuperquadraticGreenKernel_source_rows_integrable_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict Rstar,
      Integrable (fun y => Kern (x,y) * F y) (domainMeasure D.carrier) :=
  actualSuperquadraticGreenKernel_source_rows_integrable_ae
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K hK hKR F hFK

 theorem continuousSuperquadraticKernelSourcePotential_pairing
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ Rstar) (hLR : L ⊆ Rstar)
    (F G : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (hGL : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ L → G y = 0) :
    Integrable (fun x => F x * potential G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => potential F x * G x) (domainMeasure D.carrier) ∧
    ⟪T K hK hKR F,T L hL hLR G⟫_ℝ =
      (∫ x, F x * potential G x ∂domainMeasure D.carrier) ∧
    (∫ x, F x * potential G x ∂domainMeasure D.carrier) =
      ∫ x, potential F x * G x ∂domainMeasure D.carrier :=
  actualSuperquadraticKernelSourcePotential_pairing
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR K L hK hL hKR hLR F G hFK hGL

end WeightedCalderon.SuperquadraticSource
end
