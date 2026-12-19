module

public import SuperquadraticGreenRepresentation
public import SuperquadraticGreenDistribution
public import CompactKernelTests

/-! The ACTUAL native p>2 Green distribution is the kernel of the actual
variational source inverse on ALL compact smooth sources and observations,
including overlapping supports. True joint local L1, genuine compact
product tests and Fubini identify its native action with the actual
source reading pairing. No separated-support, kernel-identity or
point-representation premise is supplied. Codex AI;
retains actual inverse/readings attribution. Dimension two included. -/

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

local notation "Kdist" => actualSuperquadraticGreenDistribution
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenDistribution_on_compact_sources
    (φ ψ : SmoothTest Ropen) :
    Integrable (fun z : Space (m+1) × Space (m+1) =>
      globalGreen z * (φ z.1 * ψ z.2)) ∧
      Integrable (fun x => φ x * reading ψ x) (domainMeasure D.carrier) ∧
      Kdist (compactSourceProductTest Ropen φ ψ) =
        ∫ x, φ x * reading ψ x ∂domainMeasure D.carrier := by
  let Φ := compactSourceProductTest Ropen φ ψ
  have hd := actualSuperquadraticGreenDistribution_apply
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR Φ
  have hi := hd.1
  change Integrable (fun z : Space (m+1) × Space (m+1) =>
    globalGreen z * (φ z.1 * ψ z.2)) at hi
  have ho : Integrable (fun x => φ x * reading ψ x) (domainMeasure D.carrier) := by
    have hh : Integrable (fun x => reading ψ x * φ x) (domainMeasure D.carrier) :=
      (Nonlinear.integrable_compact_test_mul_of_continuousOn Rstar (reading ψ) φ
      (smooth ψ).continuousOn φ.continuous φ.hasCompactSupport φ.tsupport_subset).restrict
    exact hh.congr (Eventually.of_forall fun x => mul_comm (reading ψ x) (φ x))
  have hinner (x : Space (m+1)) :
      (∫ y, globalGreen (x,y) * (φ x * ψ y)) = φ x * reading ψ x := by
    have hfac : (∫ y, globalGreen (x,y) * (φ x * ψ y)) =
        φ x * ∫ y, globalGreen (x,y) * ψ y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hfac]
    by_cases hx : x ∈ Rstar
    · have hμ : (∫ y, globalGreen (x,y) * ψ y) =
          ∫ y, globalGreen (x,y) * ψ y ∂domainMeasure D.carrier := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport
          (fun ht => hy (hRΩ (ψ.tsupport_subset ht))),mul_zero]
      rw [hμ,(actualSuperquadraticGreenKernel_represents_compact_smooth_source
        D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        x hx ψ).2]
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (φ.tsupport_subset ht))
      rw [hφx,zero_mul,zero_mul]
  have hiprod : Integrable (fun z : Space (m+1) × Space (m+1) =>
      globalGreen z * (φ z.1 * ψ z.2)) ((volume : Measure (Space (m+1))).prod volume) := by
    simpa only [Measure.volume_eq_prod] using hi
  refine ⟨hi,ho,hd.2.trans ?_⟩
  change (∫ z : Space (m+1) × Space (m+1), globalGreen z * (φ z.1 * ψ z.2)) = _
  calc
    _ = ∫ x : Space (m+1), ∫ y : Space (m+1), globalGreen (x,y) * (φ x * ψ y) := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod (fun z : Space (m+1) × Space (m+1) =>
          globalGreen z * (φ z.1 * ψ z.2)) hiprod)
    _ = ∫ x, φ x * reading ψ x := integral_congr_ae (Eventually.of_forall hinner)
    _ = ∫ x, φ x * reading ψ x ∂domainMeasure D.carrier := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hRΩ (φ.tsupport_subset ht))),zero_mul]

end WeightedCalderon.SuperquadraticSource
end
