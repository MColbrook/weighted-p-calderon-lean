module

public import BoundaryJoinedDataReadings
public import BoundaryJoinedBackgroundBounds

/-! Raw original-weight specialization of the actual p>2 compact-source
smooth reading. All numeric bounds, measurability and Lp data are derived
from the original smooth positive weight and continuous fixed background,
and fixed before the boundary patch, support and source. Weight smoothness
on the regular union is derived from the genuine closure neighborhood.
The fixed background's continuity on closure and smoothness on the actual
regular union remain explicit; arbitrary-background nonlinear regularity
is not asserted. Several boundary/regular components are allowed.
Author: Codex AI; all prior attributions retained. -/

set_option autoImplicit false
set_option quotPrecheck false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable (bounds).weight_nonneg
  (bounds).weight_upper (bounds).field_memLp
local notation "e" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)

include hγ in
 theorem original_weight_smooth_on_boundaryJoined : ContDiffOn ℝ ∞ γ Rstar := by
  obtain ⟨U,hclU,hγU⟩ := hγ.1
  exact hγU.mono (fun x hx ↦ hclU (subset_closure
    (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).1))

 def continuousBoundarySourceOperator
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    Source →L[ℝ] (M).toSubmodule :=
  actualBoundarySourceOperator D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne K hK hKR

variable (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a Γ))

 def continuousBoundaryDataReading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) : Space (m+1) → ℝ :=
  actualBoundaryDataReading D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne
    (original_weight_smooth_on_boundaryJoined D γ a hγ Γ) haR K hK hKR F hFK f hf hF

local notation "reading" => continuousBoundaryDataReading D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "T" => continuousBoundarySourceOperator D hp γ a hγ haCont Γ hΓ hΓne

 theorem continuousBoundaryDataReading_smooth
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) :
    ContDiffOn ℝ ∞ (reading K hK hKR F hFK f hf hF) Rstar :=
  actualBoundaryDataReading_smooth D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne
    (original_weight_smooth_on_boundaryJoined D γ a hγ Γ) haR K hK hKR F hFK f hf hF

 theorem continuousBoundaryDataReading_ae_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    reading K hK hKR F hFK f hf hF =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ) :=
  actualBoundaryDataReading_ae_observation D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne
    (original_weight_smooth_on_boundaryJoined D γ a hγ Γ) haR K hK hKR F hFK f hf hF V hV hVR I hi

 theorem continuousBoundaryDataReading_classical_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) :
    ∀ q ∈ Rstar, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient (reading K hK hKR F hFK f hf hF) y) i) q) = f q :=
  actualBoundaryDataReading_classical_source D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne
    (original_weight_smooth_on_boundaryJoined D γ a hγ Γ) haR K hK hKR F hFK f hf hF

 theorem continuousBoundaryDataReading_reciprocity
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F G : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hGK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → G x = 0)
    (f g : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar) (hg : ContDiffOn ℝ ∞ g Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (hG : (G : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] g) :
    Integrable (fun x ↦ reading K hK hKR F hFK f hf hF x * G x) (domainMeasure D.carrier) ∧
    Integrable (fun x ↦ F x * reading K hK hKR G hGK g hg hG x) (domainMeasure D.carrier) ∧
      (∫ x, reading K hK hKR F hFK f hf hF x * G x ∂domainMeasure D.carrier) =
        ∫ x, F x * reading K hK hKR G hGK g hg hG x ∂domainMeasure D.carrier :=
  actualBoundaryDataReading_reciprocity D (bounds).lower (bounds).upper (bounds).radius hp (bounds).lower_pos
    (bounds).upper_nonneg (bounds).radius_pos γ a (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point haCont Γ hΓ hΓne
    (original_weight_smooth_on_boundaryJoined D γ a hγ Γ) haR K hK hKR F G hFK hGK f g hf hg hF hG

end WeightedCalderon.SuperquadraticSource
