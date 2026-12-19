module

public import SuperquadraticCompactRepresentation
public import BoundaryJoinedReadings

/-! The selected true superquadratic source reading is represented by the
actual kernel away from the source's actual compact support. Its canonical
operator may use a larger compact index, including the observation point;
real source uniqueness and agreement of smooth H1 readings remove that
index dependence. No representation or smooth-reading witness is assumed.
New proof: Codex AI; the constructed canonical readings
are due to Codex AI with retained attributions. -/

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

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Kern" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "T" => actualBoundarySourceOperator D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne

local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "rsource" => GreenSource.regularTestSource D.carrier Ropen D.bounded hRΩ
local notation "reading" => actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenKernel_smooth_reading_off_support
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (φ : SmoothTest Ropen) (hφK : tsupport (φ : Space (m+1) → ℝ) ⊆ K)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar)
    (hφL : tsupport (φ : Space (m+1) → ℝ) ⊆ L)
    (q : Space (m+1)) (hq : q ∈ Rstar) (hqL : q ∉ L) :
    Integrable (fun y => Kern (q,y) * φ y) (domainMeasure D.carrier) ∧
      (∫ y, Kern (q,y) * φ y ∂domainMeasure D.carrier) = reading K hK hKR φ hφK q := by
  have hFK : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → rsource φ x = 0 := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx hxK
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht => hxK (hφK ht))]
  have hFL : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ L → rsource φ x = 0 := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx hxL
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht => hxL (hφL ht))]
  obtain ⟨r,hLU,hqV,v,hv,hvrep,hI,hread⟩ := actualSuperquadraticGreenKernel_represents_source_solution
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    L hL hLR (rsource φ) hFL (T K hK hKR (rsource φ))
    (actualBoundarySourceOperator_tested D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR (rsource φ) hFK) q hq hqL
  have hVR : r.V ⊆ Rstar := subset_closure.trans r.hVR
  have hrep := actualBoundarySmoothReading_ae_observation D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK r.V r.hV hVR r.J r.hj
  have hu := actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR φ hφK
  have hEq : EqOn v (reading K hK hKR φ hφK) r.V :=
    Measure.eqOn_open_of_ae_eq (hvrep.trans hrep.symm) r.hV hv.continuousOn (hu.continuousOn.mono hVR)
  have heq : (fun y => Kern (q,y) * rsource φ y) =ᵐ[domainMeasure D.carrier]
      (fun y => Kern (q,y) * φ y) := by
    filter_upwards [GreenSource.regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with y hy
    rw [hy]
  exact ⟨hI.congr heq,(integral_congr_ae heq).symm.trans (hread.trans (hEq hqV))⟩

end WeightedCalderon.SuperquadraticSource
end
