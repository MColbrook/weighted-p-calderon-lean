module

public import SuperquadraticGreenProductEquation
public import GreenProductTranspose

/-! Actual full product-distribution equations of the superquadratic p>2 boundary-joined weighted inverse. All compact smooth product tests, literal negative DJ divergence and genuine through-diagonal local Lebesgue L1 are retained. The source-weight/background/boundary attachment hypotheses remain explicit; every analytic premise is discharged by the attributed actual kernel and pole-law constructions. This is the actual Rstar union, with multiple components and dimension two retained. No common lower gradient band, global H1 state, positivity certificate or desired distribution equation is an input. New assembly by Codex AI, adapted from the independently reviewed singular product/diagonal assembly. Reuses Mathlib Distribution.ofFun and the separately constructed diagonal pushforward measure, and attributed actual kernel proofs by Codex AI and source readings by Codex AI. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.Accessibility
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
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
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "R" => WeightedCalderon.Accessibility.boundaryJoinedRegular D.carrier a Γ
local notation "hR" => WeightedCalderon.Accessibility.boundaryJoinedRegular_isOpen D a haCont Γ
local notation "hRreg" => WeightedCalderon.Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Γ

local notation "Kern" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "γregular" => hγR
local notation "noncritical" => (fun x hx => (hRreg hx).2)

theorem actualSuperquadraticGreenKernel_second_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * secondProductForcing p γ a φ z) ∧
      (∫ z, Kern z * secondProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x) := by
  exact second_product_green_equation_of_symmetric_columns D.carrier R hR
    ((hRreg).trans inter_subset_left) p γ a γregular haR noncritical Kern
    (actualSuperquadraticGreenKernel_locallyIntegrable_joint D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR)
    (actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR)
    (actualSuperquadraticGreenKernel_point_source_columns D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR) φ

theorem actualSuperquadraticGreenDistribution_second_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSuperquadraticGreenDistribution D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        (secondProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x) := by
  have h := actualSuperquadraticGreenKernel_second_product_equation
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ
  refine ⟨h.1,?_⟩
  rw [(actualSuperquadraticGreenDistribution_apply D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    (secondProductTestForcing R hR p γ a γregular haR noncritical φ)).2]
  exact h.2.2

theorem actualSuperquadraticGreenDistribution_both_product_equations
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSuperquadraticGreenDistribution D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        (firstProductTestForcing R hR p γ a γregular haR noncritical φ) =
          (∫ x : Space (m+1), φ (x,x)) ∧
      actualSuperquadraticGreenDistribution D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        (secondProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x) :=
  ⟨(actualSuperquadraticGreenDistribution_first_product_equation
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ).1,
   (actualSuperquadraticGreenDistribution_first_product_equation
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ).2,
   (actualSuperquadraticGreenDistribution_second_product_equation
      D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR φ).2⟩

end WeightedCalderon.SuperquadraticSource
