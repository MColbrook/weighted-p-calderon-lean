module

public import SuperquadraticRoughSourceObservation
public import BoundaryJoinedObservationLocalization
public import SuperquadraticSourceVectorPairing
public import BoundarySourceObservationPairing
public import LocalIntegralTestSeparation

/-! Actual recovery of arbitrary compact L2 source solutions by the true
superquadratic Green kernel in EVERY actual local H1 observation on the
full boundary-joined regular union. No observation must contain the source
support: compact containing frames, dense overlaps and a countable subcover
prove that extension. The literal weak DJ equation is inherited from the
actual source element. No global H1 state or inverse/regularity certificate.
Author: Codex AI; reuses actual canonical inverse and
any-observation load identity by Codex AI with attribution. -/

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

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "vec" => actualCompactBoundarySourceVector D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "potential" => actualSuperquadraticKernelSourcePotential
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR


 theorem actualSuperquadraticKernelSourcePotential_ae_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) :
    potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ) := by
  apply boundaryJoined_observation_localization D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
    (T K hK hKR F) (potential F) ?_ V hV hVR I hi
  intro W hW hKW hWR J hj
  exact actualSuperquadraticKernelSourcePotential_ae_observation_containing_support
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK W hW hKW hWR J hj

 theorem actualSuperquadraticKernelSourcePotential_local_H1_and_equation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar) :
    ∃ V : Set (Space (m+1)), ∃ hV : IsOpen V, L ⊆ V ∧ closure V ⊆ Rstar ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) ∧
        potential F =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (T K hK hKR F)) : Space (m+1) → ℝ) ∧
        ∀ φ : SmoothTest D.carrier, tsupport (φ : Space (m+1) → ℝ) ⊆ V →
          Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
            (wkpGradientCLM (I (T K hK hKR F)) x),gradient (φ : Space (m+1) → ℝ) x⟫_ℝ)
            (domainMeasure D.carrier) ∧
          Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
          (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I (T K hK hKR F)) x),
              gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
            ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  obtain ⟨V,hV,hLV,_hVc,hVR,I,hi,_hb⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne L hL hLR
  have hVR' : V ⊆ Rstar := fun x hx ↦ hVR (subset_closure hx)
  refine ⟨V,hV,hLV,hVR,I,hi,
    actualSuperquadraticKernelSourcePotential_ae_observation
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      K hK hKR F hFK V hV hVR' I hi,?_⟩
  intro φ hφ
  exact source_equation_regular_test D C hp hC γ a hγm hγnonneg hγC ha V hV I hi
    F (T K hK hKR F)
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK) φ hφ

end WeightedCalderon.SuperquadraticSource
end
