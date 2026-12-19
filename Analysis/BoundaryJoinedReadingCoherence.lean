module

public import BoundaryJoinedReadings

/-! True support-choice coherence of actual superquadratic source readings.
The selected form vector is independent of every compact enclosing support
on which the actual source is supported. Actual local H1 compatibility
then gives POINTWISE coherence of its smooth readings on all Rstar.
Thus a genuine compact test has a canonical smooth reading using its own
actual support, and arbitrary compact smooth sources have genuine integral
reciprocity without a supplied common support window. No global H1 state,
common anchor or Green/symmetry certificate is assumed.
Author: Codex AI; all earlier attributions retained. -/

set_option autoImplicit false
set_option quotPrecheck false

@[expose] public section

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff
open SobolevSpace.GraphSpace

set_option maxHeartbeats 3200000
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

local notation "reading" => actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualBoundarySourceOperator_support_independent
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ Rstar) (hLR : L ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hFL : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ L → F x = 0) :
    T K hK hKR F = T L hL hLR F :=
  actualBoundarySourceOperator_unique D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne L hL hLR F hFL (T K hK hKR F)
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK)

 theorem actualBoundarySmoothReading_support_independent
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ Rstar) (hLR : L ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (hφL : tsupport (φ : Space (m+1) → ℝ) ⊆ L) :
    EqOn (reading K hK hKR φ hφK) (reading L hL hLR φ hφL) Rstar := by
  have hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → rsource φ x = 0 := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx hxK
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht ↦ hxK (hφK ht))]
  have hFL : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ L → rsource φ x = 0 := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx hxL
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht ↦ hxL (hφL ht))]
  have hT := actualBoundarySourceOperator_support_independent D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K L hK hL hKR hLR (rsource φ) hFK hFL
  intro q hq
  obtain ⟨V,hV,hqV,_hVc,hVR,I,hi,_⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne {q} isCompact_singleton (singleton_subset_iff.mpr hq)
  have hVR' : V ⊆ Rstar := fun x hx ↦ hVR (subset_closure hx)
  have h1 := actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK V hV hVR' I hi
  have h2 := actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR L hL hLR φ hφL V hV hVR' I hi
  rw [hT] at h1
  exact Measure.eqOn_open_of_ae_eq (h1.trans h2.symm) hV
    ((actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK).continuousOn.mono hVR')
    ((actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR L hL hLR φ hφL).continuousOn.mono hVR')
    (hqV (mem_singleton q))

/-- Canonical source reading of a genuine compact smooth test; its enclosing
compact support is constructed from that test, not supplied as a certificate. -/
 def actualCompactBoundaryReading (φ : SmoothTest Ropen) : Space (m+1) → ℝ :=
  reading (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset φ subset_rfl

local notation "compactReading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualCompactBoundaryReading_smooth (φ : SmoothTest Ropen) :
    ContDiffOn ℝ ∞ (compactReading φ) Rstar :=
  actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR _ φ.hasCompactSupport φ.tsupport_subset φ subset_rfl

 theorem actualCompactBoundaryReading_eq_on_support_window
    (φ : SmoothTest Ropen) (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K) :
    EqOn (compactReading φ) (reading K hK hKR φ hφK) Rstar :=
  actualBoundarySmoothReading_support_independent D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    _ K φ.hasCompactSupport hK φ.tsupport_subset hKR φ subset_rfl hφK

 theorem actualCompactBoundaryReading_classical_source (φ : SmoothTest Ropen) :
    ∀ q ∈ Rstar, -(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun y ↦ fluxDerivative p (γ y) (a y) (gradient (compactReading φ) y) i) q) = φ q :=
  actualBoundarySmoothReading_classical_source D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR _ φ.hasCompactSupport φ.tsupport_subset φ subset_rfl

 theorem actualCompactBoundaryReading_integral_reciprocity (φ ψ : SmoothTest Ropen) :
    Integrable (fun x ↦ compactReading φ x * ψ x) (domainMeasure D.carrier) ∧
    Integrable (fun x ↦ φ x * compactReading ψ x) (domainMeasure D.carrier) ∧
      (∫ x, compactReading φ x * ψ x ∂domainMeasure D.carrier) =
        ∫ x, φ x * compactReading ψ x ∂domainMeasure D.carrier := by
  let K := tsupport (φ : Space (m+1) → ℝ) ∪ tsupport (ψ : Space (m+1) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.union ψ.hasCompactSupport
  have hKR : K ⊆ Rstar := union_subset φ.tsupport_subset ψ.tsupport_subset
  have hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K := subset_union_left
  have hψK : tsupport (ψ : Space (m+1) → ℝ) ⊆ K := subset_union_right
  have hφeq := actualCompactBoundaryReading_eq_on_support_window D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ K hK hKR hφK
  have hψeq := actualCompactBoundaryReading_eq_on_support_window D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR ψ K hK hKR hψK
  have h1 : (fun x ↦ compactReading φ x * ψ x) = fun x ↦ reading K hK hKR φ hφK x * ψ x := by
    funext x
    by_cases hx : x ∈ Rstar
    · rw [hφeq hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (ψ.tsupport_subset ht)),mul_zero,mul_zero]
  have h2 : (fun x ↦ φ x * compactReading ψ x) = fun x ↦ φ x * reading K hK hKR ψ hψK x := by
    funext x
    by_cases hx : x ∈ Rstar
    · rw [hψeq hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (φ.tsupport_subset ht)),zero_mul,zero_mul]
  rw [h1,h2]
  exact actualBoundarySmoothReading_integral_reciprocity D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ ψ hφK hψK

end WeightedCalderon.SuperquadraticSource
