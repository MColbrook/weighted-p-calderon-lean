module

public import TestSourceNonnegative
public import BoundaryJoinedReadings

/-! Positivity of the actual p>2 compact-source operator and its genuine
smooth readings on the full boundaryJoinedRegular union. The true source
test identity and nonnegative L2 data discharge the abstract test inequality.
Every genuine local H1 readout is nonnegative almost everywhere; actual
reading compatibility and continuity yield pointwise nonnegativity on the
whole regular union. No global H1 state, common exterior anchor, common
lower-gradient band, inverse positivity or Green certificate is an input.
Dimension two and multiple regular/boundary components are retained.
New proof: Codex AI, using the attributed actual
source/readout and smooth-probe proofs of Codex AI,
pinned Mathlib and selectively checked PDEAtlas Apache-2.0 foundations. -/

set_option autoImplicit false
set_option quotPrecheck false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff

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

 theorem actualBoundarySource_readout_nonnegative
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (hFnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
      0 ≤ wkpBaseCoordinateCLM (I (T K hK hKR F)) x := by
  apply local_readout_nonnegative_of_test_pairing D C hp hC γ a hγm hγnonneg hγC ha
    (T K hK hKR F) ?_ V hV I hi
  intro φ hφ
  rw [actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK φ]
  apply integral_nonpos_of_ae
  exact hFnonneg.mono (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hx (hφ x))

variable (hγR : ContDiffOn ℝ ∞ γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a Γ))

local notation "reading" => actualBoundaryDataReading D c C N hp hc hC hN γ a hγm ham
  hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualBoundaryDataReading_nonnegative
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0)
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ ∞ f Rstar)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) Rstar] f)
    (hFnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x) :
    ∀ q ∈ Rstar, 0 ≤ reading K hK hKR F hFK f hf hF q := by
  intro q hq
  obtain ⟨V,hV,hqV,_hVc,hVR,I,hi,_⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne {q} isCompact_singleton (singleton_subset_iff.mpr hq)
  have hVR' : V ⊆ Rstar := fun x hx ↦ hVR (subset_closure hx)
  have hpositive := actualBoundarySource_readout_nonnegative D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR F hFK hFnonneg V hV I hi
  have hr := actualBoundaryDataReading_ae_observation D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR F hFK f hf hF
    V hV hVR' I hi
  have hmin : (fun x ↦ min (reading K hK hKR F hFK f hf hF x) 0)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V] (fun _ ↦ 0) := by
    filter_upwards [hpositive,hr] with x hx hxr
    rw [hxr]
    exact min_eq_right hx
  have hv := (actualBoundaryDataReading_smooth D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR F hFK f hf hF).continuousOn.mono hVR'
  have hmcont : ContinuousOn (fun x ↦ min (reading K hK hKR F hFK f hf hF x) 0) V :=
    continuous_min.comp_continuousOn (hv.prodMk continuousOn_const)
  have heq := Measure.eqOn_open_of_ae_eq hmin hV hmcont continuousOn_const
  have hz := heq (hqV (mem_singleton q))
  change min (reading K hK hKR F hFK f hf hF q) 0 = 0 at hz
  by_contra hn
  have hlt : reading K hK hKR F hFK f hf hF q < 0 := lt_of_not_ge hn
  rw [min_eq_left hlt.le] at hz
  exact hlt.ne hz

local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "rsource" => GreenSource.regularTestSource D.carrier Ropen D.bounded hRΩ

 theorem actualBoundarySmoothReading_nonnegative
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (hφnonneg : ∀ x ∈ Rstar, 0 ≤ φ x) :
    ∀ q ∈ Rstar, 0 ≤ actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK q := by
  have hFnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ rsource φ x := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx
    rw [hx]
    by_cases hxR : x ∈ Rstar
    · exact hφnonneg x hxR
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hxR (φ.tsupport_subset ht))]
  exact actualBoundaryDataReading_nonnegative D c C N hp hc hC hN γ a hγm ham
    hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (rsource φ)
    (GreenSource.regularTestSource_supported_of_tsupport_subset D.carrier Ropen D.bounded hRΩ K φ hφK)
    φ φ.contDiff.contDiffOn
    (GreenSource.regularTestSource_ae_on_region D.carrier Ropen D.bounded hRΩ φ) hFnonneg

end WeightedCalderon.SuperquadraticSource
