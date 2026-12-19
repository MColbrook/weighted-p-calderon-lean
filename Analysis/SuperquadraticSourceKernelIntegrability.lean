module

public import SuperquadraticGreenRepresentation
public import PositiveKernelSourceIntegrability

/-! Genuine joint kernel/source/test integrability for arbitrary ACTUAL
compactly supported L2 data, including across the pole. A real smooth
compact cutoff dominates the observation test; its ACTUAL inverse
reading controls the true column integral uniformly on the source
compact set. Kernel positivity and finite-volume L2-to-L1 then discharge
every premise of the proved Tonelli domination lemma. No pole-L2 row,
smoothness of the rough source, or integrability certificate is an input.
Codex AI; includes dimension two. -/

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

 theorem actualSuperquadraticGreenKernel_source_test_integrable
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (φ : SmoothTest Ropen) :
    Integrable (fun z : Space (m+1) × Space (m+1) =>
      globalGreen z * (φ z.1 * F z.2))
      ((domainMeasure D.carrier).prod (domainMeasure D.carrier)) := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) :=
    ⟨by
      change (volume : Measure (Space (m+1))).restrict (D.carrier : Set (Space (m+1))) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨b,hb⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (tsupport (φ : Space (m+1) → ℝ)) Rstar φ.hasCompactSupport hR φ.tsupport_subset
  let θ : SmoothTest Ropen :=
    (|b|+1) • (⟨χ,hχ,hχc,hχR⟩ : SmoothTest Ropen)
  have hdom (x : Space (m+1)) : |φ x| ≤ θ x := by
    change |φ x| ≤ (|b|+1) * χ x
    by_cases hx : x ∈ tsupport (φ : Space (m+1) → ℝ)
    · rw [hχone (hLV hx),mul_one]
      calc
        |φ x| ≤ b := by simpa only [Real.norm_eq_abs] using hb x
        _ ≤ |b|+1 := (le_abs_self _).trans (by linarith)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact mul_nonneg (by positivity) (hχrange x).1
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((smooth θ).continuousOn.mono hKR)
  have hcol (y : Space (m+1)) (hy : y ∈ K) :
      Integrable (fun x => globalGreen (x,y) * θ x) (domainMeasure D.carrier) ∧
        (∫ x, globalGreen (x,y) * θ x ∂domainMeasure D.carrier) ≤ B := by
    have hr := actualSuperquadraticGreenKernel_represents_compact_smooth_source
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      y (hKR hy) θ
    have he : (fun x => globalGreen (y,x) * θ x) =ᵐ[domainMeasure D.carrier]
        fun x => globalGreen (x,y) * θ x := by
      filter_upwards with x
      rw [actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR y x]
    refine ⟨hr.1.congr he,?_⟩
    calc
      _ = ∫ x, globalGreen (y,x) * θ x ∂domainMeasure D.carrier :=
        (integral_congr_ae he).symm
      _ = reading θ y := hr.2
      _ ≤ |reading θ y| := le_abs_self _
      _ ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy
  have hFI : Integrable (F : Space (m+1) → ℝ) (domainMeasure D.carrier) :=
    (Lp.memLp F).integrable (by norm_num)
  have ht := positive_kernel_source_test_integrable (domainMeasure D.carrier) globalGreen
    (actualSuperquadraticGreenKernel_measurable D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).aestronglyMeasurable
    (fun z => actualSuperquadraticGreenKernel_nonnegative D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR z.1 z.2)
    K F φ θ hFI hFK φ.continuous.aestronglyMeasurable θ.continuous.aestronglyMeasurable hdom B hcol
  exact ht.congr (Eventually.of_forall fun z => by ring)

end WeightedCalderon.SuperquadraticSource
end
