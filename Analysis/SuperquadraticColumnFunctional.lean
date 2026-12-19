module

public import SuperquadraticSourcePointValue
public import SuperquadraticGreenNonnegative
public import SuperquadraticGreenIntegrability
public import CompactColumnFunctionals

/-! Genuine positive compact-source column integrals of the actual p>2
weighted Green kernel. Actual through-pole local L1 proves integrability;
actual kernel/source positivity and true off-support source representation
show that their discrepancy is a scalar point-evaluation residual.
No pole-L2 row or desired representation certificate is supplied.
New assembly: Codex AI; includes dimension two. -/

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


 theorem actualSuperquadraticGreenKernel_integrable_on_compact
    (q : Space (m+1)) (hq : q ∈ Rstar)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    Integrable (fun y => globalGreen (q,y)) (SobolevSpace.domainMeasure (m+1) K) := by
  change IntegrableOn (fun y => globalGreen (q,y)) K (volume : Measure (Space (m+1)))
  exact (actualSuperquadraticGreenKernel_locallyIntegrable_rows
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    q hq).integrableOn_compact_subset hKR hK

local notation "compactIntegrable" => actualSuperquadraticGreenKernel_integrable_on_compact
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "point" => actualSuperquadraticSourcePointValue
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 def actualSuperquadraticGreenColumnIntegral (q : Space (m+1)) (hq : q ∈ Rstar) :
    SmoothTest Ropen →ₗ[ℝ] ℝ :=
  compactColumnIntegral D.carrier Ropen hRΩ (fun y => globalGreen (q,y))
    (compactIntegrable q hq)

local notation "column" => actualSuperquadraticGreenColumnIntegral
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticGreenColumnIntegral_nonnegative
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : SmoothTest Ropen)
    (hφ : ∀ x ∈ Rstar, 0 ≤ φ x) : 0 ≤ column q hq φ :=
  compactColumnIntegral_nonnegative D.carrier Ropen hRΩ (fun y => globalGreen (q,y))
    (compactIntegrable q hq)
    (fun y => actualSuperquadraticGreenKernel_nonnegative D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q y) φ hφ

 theorem actualSuperquadraticSourcePointValue_residual_eq_mul_value
    (q : Space (m+1)) (hq : q ∈ Rstar) (η : SmoothTest Ropen) (hηq : η q = 1)
    (φ : SmoothTest Ropen) :
    point q hq φ - column q hq φ = φ q * (point q hq η - column q hq η) := by
  apply positive_source_residual_eq_mul_value (point q hq) (column q hq)
    (actualSuperquadraticSourcePointValue_nonnegative D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq)
    (actualSuperquadraticGreenColumnIntegral_nonnegative D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq)
    q hq ?_ η hηq φ
  intro ψ hψ
  have hrep := actualSuperquadraticGreenKernel_smooth_reading_off_support
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset ψ subset_rfl
    (tsupport (ψ : Space (m+1) → ℝ)) ψ.hasCompactSupport ψ.tsupport_subset subset_rfl
    q hq hψ
  exact hrep.2.symm

end WeightedCalderon.SuperquadraticSource
end
