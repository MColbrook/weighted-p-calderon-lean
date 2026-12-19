module

public import BoundaryJoinedDataReadings
public import RegularTestSourceSupport

/-! Genuine compact smooth test-source specialization of the already proved
actual L2 data reading. All solution, classical PDE, local representative
and reciprocity properties are obtained from the accepted actual data
construction. Named source-support and source-AE lemmas supply the genuine
input classes; no inverse/smoothness or symmetry certificate is introduced.
The public test API preserves full-union compatibility with every actual
local H1 observation. Author: Codex AI;
all earlier source/regularity/gluing attributions retained. -/

set_option autoImplicit false
set_option quotPrecheck false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
open SobolevSpace.GraphSpace

set_option maxHeartbeats 1500000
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

local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "rsource" => GreenSource.regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
local notation "data" => actualBoundarySourceRealization D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

local notation "sourceSupport" => GreenSource.regularTestSource_supported_of_tsupport_subset
  D.carrier Ropen D.bounded hRΩ
local notation "sourceAE" => GreenSource.regularTestSource_ae_on_region D.carrier Ropen D.bounded hRΩ
local notation "dataReading" => actualBoundaryDataReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 def actualBoundarySmoothReading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) : Space (m+1) → ℝ :=
  dataReading K hK hKR (rsource φ) (sourceSupport K φ hφK) φ φ.contDiff.contDiffOn (sourceAE φ)

local notation "reading" => actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualBoundarySmoothReading_smooth
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    ContDiffOn ℝ ∞ (reading K hK hKR φ hφK) Rstar :=
  actualBoundaryDataReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (rsource φ)
    (sourceSupport K φ hφK) φ φ.contDiff.contDiffOn (sourceAE φ)

 theorem actualBoundarySmoothReading_ae_observation
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hVR : V ⊆ Rstar)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D V hV ψ) :
    reading K hK hKR φ hφK =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I (T K hK hKR (rsource φ))) : Space (m+1) → ℝ) :=
  actualBoundaryDataReading_ae_observation D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (rsource φ)
    (sourceSupport K φ hφK) φ φ.contDiff.contDiffOn (sourceAE φ) V hV hVR I hi

include hγR haR in
 theorem actualBoundarySmoothReading_exists
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ ∞ v Rstar ∧
      ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
        ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
          (∀ ψ : SmoothTest D.carrier, I (e ψ) = testRestriction D V hV ψ) →
          v =ᵐ[SobolevSpace.domainMeasure (m+1) V]
            (wkpBaseCoordinateCLM (I (T K hK hKR (rsource φ))) : Space (m+1) → ℝ) :=
  ⟨reading K hK hKR φ hφK,
    actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK,
    actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK⟩

 theorem actualBoundarySmoothReading_classical_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    ∀ q ∈ Rstar, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient (reading K hK hKR φ hφK) y) i) q) = φ q :=
  actualBoundaryDataReading_classical_source D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (rsource φ)
    (sourceSupport K φ hφK) φ φ.contDiff.contDiffOn (sourceAE φ)

 theorem actualBoundarySmoothReading_pairing_eq_form
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ ψ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (hψK : tsupport (ψ : Space (m+1) → ℝ) ⊆ K) :
    Integrable (fun x ↦ φ x * reading K hK hKR ψ hψK x) (domainMeasure D.carrier) ∧
      (∫ x, φ x * reading K hK hKR ψ hψK x ∂domainMeasure D.carrier) =
        ⟪T K hK hKR (rsource φ),T K hK hKR (rsource ψ)⟫_ℝ := by
  have hw := actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR ψ hψK
  have hpair := actualBoundarySource_pairing_with_reading D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
    (rsource φ) (rsource ψ) (sourceSupport K φ hφK) (reading K hK hKR ψ hψK) hw
  have heq : (fun x ↦ rsource φ x * reading K hK hKR ψ hψK x)
      =ᵐ[domainMeasure D.carrier] (fun x ↦ φ x * reading K hK hKR ψ hψK x) :=
    (GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ).mono
      (fun x hx ↦ congrArg (· * reading K hK hKR ψ hψK x) hx)
  exact ⟨hpair.1.congr heq,(integral_congr_ae heq).symm.trans hpair.2⟩

 theorem actualBoundarySmoothReading_integral_reciprocity
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ ψ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (hψK : tsupport (ψ : Space (m+1) → ℝ) ⊆ K) :
    Integrable (fun x ↦ reading K hK hKR φ hφK x * ψ x) (domainMeasure D.carrier) ∧
    Integrable (fun x ↦ φ x * reading K hK hKR ψ hψK x) (domainMeasure D.carrier) ∧
      (∫ x, reading K hK hKR φ hφK x * ψ x ∂domainMeasure D.carrier) =
        ∫ x, φ x * reading K hK hKR ψ hψK x ∂domainMeasure D.carrier := by
  have h := actualBoundaryDataReading_reciprocity D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (rsource φ) (rsource ψ)
    (sourceSupport K φ hφK) (sourceSupport K ψ hψK) φ ψ φ.contDiff.contDiffOn ψ.contDiff.contDiffOn
    (sourceAE φ) (sourceAE ψ)
  have heq1 : (fun x ↦ reading K hK hKR φ hφK x * rsource ψ x)
      =ᵐ[domainMeasure D.carrier] (fun x ↦ reading K hK hKR φ hφK x * ψ x) :=
    (GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ ψ).mono
      (fun x hx ↦ congrArg (reading K hK hKR φ hφK x * ·) hx)
  have heq2 : (fun x ↦ rsource φ x * reading K hK hKR ψ hψK x)
      =ᵐ[domainMeasure D.carrier] (fun x ↦ φ x * reading K hK hKR ψ hψK x) :=
    (GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ).mono
      (fun x hx ↦ congrArg (· * reading K hK hKR ψ hψK x) hx)
  exact ⟨h.1.congr heq1,h.2.1.congr heq2,
    (integral_congr_ae heq1).symm.trans (h.2.2.trans (integral_congr_ae heq2))⟩

end WeightedCalderon.SuperquadraticSource
