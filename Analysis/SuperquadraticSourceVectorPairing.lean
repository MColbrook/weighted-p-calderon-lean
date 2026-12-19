module

public import SuperquadraticKernelPairing
public import BoundaryJoinedPairings

/-! Actual compact-source Riesz vectors and their true bilinear Green
pairing. The actual scalar source-reading pairing equals the weighted
Hilbert inner product of the SAME constructed canonical source vectors;
the actual native Green distribution therefore is the kernel of that
variational inverse on all compact smooth source pairs, with overlapping
supports allowed. No pairing/inverse/representation premise is supplied.
Codex AI; reuses actual source/readout reciprocity
by Codex AI and attributed Hilbert foundations. -/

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
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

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

 def actualCompactBoundarySourceVector (φ : SmoothTest Ropen) : (M).toSubmodule :=
  T (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset (rsource φ)

local notation "vec" => actualCompactBoundarySourceVector D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne

 theorem actualCompactBoundarySource_pairing (φ ψ : SmoothTest Ropen) :
    Integrable (fun x => φ x * reading ψ x) (domainMeasure D.carrier) ∧
      (∫ x, φ x * reading ψ x ∂domainMeasure D.carrier) = ⟪vec φ,vec ψ⟫_ℝ := by
  let K := tsupport (φ : Space (m+1) → ℝ) ∪ tsupport (ψ : Space (m+1) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.union ψ.hasCompactSupport
  have hKR : K ⊆ Rstar := union_subset φ.tsupport_subset ψ.tsupport_subset
  have hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K := subset_union_left
  have hψK : tsupport (ψ : Space (m+1) → ℝ) ⊆ K := subset_union_right
  have hS (η : SmoothTest Ropen) (L : Set (Space (m+1)))
      (hηL : tsupport (η : Space (m+1) → ℝ) ⊆ L) :
      ∀ᵐ x ∂domainMeasure D.carrier, x ∉ L → rsource η x = 0 := by
    filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ η] with x hx hxL
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht => hxL (hηL ht))]
  let w := actualBoundarySmoothReading D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR ψ hψK
  have hw : ∀ V : Set (Space (m+1)), ∀ hV : IsOpen V, V ⊆ Rstar →
      ∀ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ η : SmoothTest D.carrier, I (e η) = testRestriction D V hV η) →
        w =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (I (T K hK hKR (rsource ψ))) : Space (m+1) → ℝ) := by
    intro V hV hVR I hi
    exact actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      K hK hKR ψ hψK V hV hVR I hi
  have hpair := actualBoundarySource_pairing_with_reading D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    K hK hKR (rsource φ) (rsource ψ) (hS φ K hφK) w hw
  have hr := actualCompactBoundaryReading_eq_on_support_window D c C N
    hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR ψ K hK hKR hψK
  have hEq : (fun x => rsource φ x * w x) =ᵐ[domainMeasure D.carrier]
      fun x => φ x * reading ψ x := by
    filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx
    rw [hx]
    by_cases hxR : x ∈ Rstar
    · rw [hr hxR]
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hxR (φ.tsupport_subset ht))
      rw [hφx,zero_mul,zero_mul]
  have hTF := actualBoundarySourceOperator_support_independent D c C N
    hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    (tsupport (φ : Space (m+1) → ℝ)) K φ.hasCompactSupport hK φ.tsupport_subset hKR
    (rsource φ) (hS φ _ subset_rfl) (hS φ K hφK)
  have hTG := actualBoundarySourceOperator_support_independent D c C N
    hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne
    (tsupport (ψ : Space (m+1) → ℝ)) K ψ.hasCompactSupport hK ψ.tsupport_subset hKR
    (rsource ψ) (hS ψ _ subset_rfl) (hS ψ K hψK)
  refine ⟨hpair.1.congr hEq,?_⟩
  calc
    _ = ∫ x, rsource φ x * w x ∂domainMeasure D.carrier := (integral_congr_ae hEq).symm
    _ = ⟪vec φ,vec ψ⟫_ℝ := by
      change _ = ⟪T (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset (rsource φ),
        T (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset (rsource ψ)⟫_ℝ
      rw [hTF,hTG]
      exact hpair.2

 theorem actualSuperquadraticGreenDistribution_compact_source_form
    (φ ψ : SmoothTest Ropen) :
    actualSuperquadraticGreenDistribution D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      (compactSourceProductTest Ropen φ ψ) = ⟪vec φ,vec ψ⟫_ℝ :=
  (actualSuperquadraticGreenDistribution_on_compact_sources D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ ψ).2.2.trans
      (actualCompactBoundarySource_pairing D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ ψ).2

end WeightedCalderon.SuperquadraticSource
end
