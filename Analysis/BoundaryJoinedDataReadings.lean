module

public import BoundaryJoinedClassical
public import BoundaryJoinedPairings

/-! Selected smooth readings for genuine compactly supported L2 sources
with a literal smooth forcing representative. The operator is selected from
proved actual Riesz existence, and the reading is chosen only after actual
H1/elliptic construction and full-union gluing. The forcing and reading
are ordinary real functions with proved AE identities. Inhomogeneous
negative DJ divergence and same-K integral reciprocity are proved from
actual weak/all-form equations. No source, smooth-solution, reciprocity,
common-anchor or global-H1 certificate is supplied.
Author: Codex AI; prior attributions retained. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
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

variable (hγR : ContDiffOn ℝ ∞ γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a Γ))

local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

 def actualBoundaryDataReading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) : Space (m+1) → ℝ :=
  (actualBoundarySource_exists_smooth_reading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR hγR haR F hFK f hf hF).choose

local notation "reading" => actualBoundaryDataReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualBoundaryDataReading_smooth
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) :
    ContDiffOn ℝ ∞ (reading K hK hKR F hFK f hf hF) Rstar :=
  (actualBoundarySource_exists_smooth_reading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR hγR haR F hFK f hf hF).choose_spec.1

 theorem actualBoundaryDataReading_ae_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    reading K hK hKR F hFK f hf hF =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ) :=
  (actualBoundarySource_exists_smooth_reading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR hγR haR F hFK f hf hF).choose_spec.2 V hV hVR I hi

 theorem actualBoundaryDataReading_classical_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f) :
    ∀ q ∈ Rstar, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient (reading K hK hKR F hFK f hf hF) y) i) q) = f q := by
  apply boundaryJoined_reading_classical_source D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR F f hf hF
    (T K hK hKR F)
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK)
    (reading K hK hKR F hFK f hf hF)
    (actualBoundaryDataReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR F hFK f hf hF)
  exact actualBoundaryDataReading_ae_observation D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR F hFK f hf hF

 theorem actualBoundaryDataReading_reciprocity
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F G : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hGK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → G x = 0)
    (f g : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar) (hg : ContDiffOn ℝ ∞ g Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (hG : (G : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] g) :
    Integrable (fun x ↦ reading K hK hKR F hFK f hf hF x * G x) (domainMeasure D.carrier) ∧
    Integrable (fun x ↦ F x * reading K hK hKR G hGK g hg hG x) (domainMeasure D.carrier) ∧
      (∫ x, reading K hK hKR F hFK f hf hF x * G x ∂domainMeasure D.carrier) =
        ∫ x, F x * reading K hK hKR G hGK g hg hG x ∂domainMeasure D.carrier := by
  apply actualBoundarySource_reading_reciprocity D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F G hFK hGK
    (reading K hK hKR F hFK f hf hF) (reading K hK hKR G hGK g hg hG)
  · exact actualBoundaryDataReading_ae_observation D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR F hFK f hf hF
  · exact actualBoundaryDataReading_ae_observation D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR G hGK g hg hG

end WeightedCalderon.SuperquadraticSource
