module

public import BoundaryJoinedReadingCoherence
public import BoundarySourceNonnegative
public import ContinuousTestSeparation

/-! The ACTUAL compact-source inverse reading at each point is a positive
real linear functional. Source-support coherence and genuine source
reciprocity prove additivity/scaling by actual compact-test separation;
no point-evaluation continuity on H1 is assumed. The real source positivity
theorem supplies positivity. New proof: Codex AI;
actual coherent readings/positivity by Codex AI.
Includes dimension two and all original boundary-joined components. -/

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

 theorem superquadraticCompactReading_add (φ ψ : SmoothTest Ropen) :
    EqOn (reading (φ+ψ)) (fun x => reading φ x + reading ψ x) Rstar := by
  apply continuous_eq_of_compact_test_pairings D.carrier Rstar hR hRΩ _ _
    (smooth (φ+ψ)).continuousOn ((smooth φ).continuousOn.add (smooth ψ).continuousOn)
  intro η
  have hsum := reciprocity (φ+ψ) η
  have hφ := reciprocity φ η
  have hψ := reciprocity ψ η
  calc
    (∫ x, reading (φ+ψ) x * η x ∂domainMeasure D.carrier) =
        ∫ x, (φ+ψ) x * reading η x ∂domainMeasure D.carrier := hsum.2.2
    _ = (∫ x, φ x * reading η x ∂domainMeasure D.carrier) +
        ∫ x, ψ x * reading η x ∂domainMeasure D.carrier := by
      change (∫ x, (φ x+ψ x) * reading η x ∂domainMeasure D.carrier) = _
      simp only [add_mul]
      exact integral_add hφ.2.1 hψ.2.1
    _ = ∫ x, (reading φ x + reading ψ x) * η x ∂domainMeasure D.carrier := by
      rw [← hφ.2.2,← hψ.2.2,← integral_add hφ.1 hψ.1]
      apply integral_congr_ae
      filter_upwards with x
      ring

 theorem superquadraticCompactReading_smul (t : ℝ) (φ : SmoothTest Ropen) :
    EqOn (reading (t • φ)) (fun x => t * reading φ x) Rstar := by
  apply continuous_eq_of_compact_test_pairings D.carrier Rstar hR hRΩ _ _
    (smooth (t • φ)).continuousOn (continuousOn_const.mul (smooth φ).continuousOn)
  intro η
  have ht := reciprocity (t • φ) η
  have hφ := reciprocity φ η
  calc
    (∫ x, reading (t • φ) x * η x ∂domainMeasure D.carrier) =
        ∫ x, (t • φ) x * reading η x ∂domainMeasure D.carrier := ht.2.2
    _ = t * ∫ x, φ x * reading η x ∂domainMeasure D.carrier := by
      change (∫ x, (t * φ x) * reading η x ∂domainMeasure D.carrier) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = t * ∫ x, reading φ x * η x ∂domainMeasure D.carrier := by rw [← hφ.2.2]
    _ = ∫ x, (t * reading φ x) * η x ∂domainMeasure D.carrier := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring

 def actualSuperquadraticSourcePointValue (q : Space (m+1)) (hq : q ∈ Rstar) :
    SmoothTest Ropen →ₗ[ℝ] ℝ where
  toFun φ := reading φ q
  map_add' φ ψ := superquadraticCompactReading_add D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ ψ hq
  map_smul' t φ := by
    change reading (t • φ) q = t * reading φ q
    exact superquadraticCompactReading_smul D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR t φ hq

 theorem actualSuperquadraticSourcePointValue_nonnegative
    (q : Space (m+1)) (hq : q ∈ Rstar) (φ : SmoothTest Ropen) (hφ : ∀ x ∈ Rstar, 0 ≤ φ x) :
    0 ≤ actualSuperquadraticSourcePointValue D c C N hp hc hC hN γ a
      hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR q hq φ := by
  change 0 ≤ reading φ q
  exact actualBoundarySmoothReading_nonnegative D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset φ subset_rfl hφ q hq

end WeightedCalderon.SuperquadraticSource
end
