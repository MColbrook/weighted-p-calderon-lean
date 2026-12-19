module

public import ContinuousSuperquadraticGreenKernel
public import SuperquadraticGreenDiagonalAction

/-! Native product equations for the raw original-weight specialization of
the actual superquadratic Green kernel. The exact numerical selector
actualContinuousSourceBounds is shared with the actual source operator,
source readings, kernel and distribution. Every cap and measurability/Lp
input is derived before the boundary patch, support and source.

The operator distributions are the literal actions Kdist(Lx test) and
Kdist(Ly test), as shown by their application theorems. Both equal the
independently constructed Lebesgue diagonal distribution. Product tests
may meet the diagonal, and actual integrability is retained. The domain
is the entire boundary-joined regular union, with multiple components
and dimension two included.

The fixed field's genuine continuity on closure and smoothness on that
regular union remain hypotheses. This module does not prove arbitrary
original critical-background or boundary regularity.

New specialization: Codex AI. Reuses the separately reviewed
product and native diagonal proofs by Codex AI, the actual Green kernel
by Codex AI, actual original-weight bounds and readings by
Codex AI, and Mathlib native distributions. -/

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
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))

local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "γsmooth" => original_weight_smooth_on_boundaryJoined D γ a hγ Γ
local notation "noncritical" =>
  (fun x hx => (boundaryJoinedRegular_subset_regular D.carrier a Γ hx).2)
local notation "Kern" =>
  continuousSuperquadraticGreenKernel D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "Kdist" =>
  continuousSuperquadraticGreenDistribution D hp γ a hγ haCont Γ hΓ hΓne haR
local notation "Lx" =>
  firstProductTestForcing Rstar hR p γ a γsmooth haR noncritical
local notation "Ly" =>
  secondProductTestForcing Rstar hR p γ a γsmooth haR noncritical

def continuousSuperquadraticGreenFirstOperatorDistribution :
    Distribution (kernelProductDomain Rstar hR) ℝ ⊤ :=
  actualSuperquadraticGreenFirstOperatorDistribution
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

def continuousSuperquadraticGreenSecondOperatorDistribution :
    Distribution (kernelProductDomain Rstar hR) ℝ ⊤ :=
  actualSuperquadraticGreenSecondOperatorDistribution
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

theorem continuousSuperquadraticGreenKernel_first_product_equation
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * firstProductForcing p γ a φ z) ∧
      (∫ z, Kern z * firstProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x) :=
  actualSuperquadraticGreenKernel_first_product_equation
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR φ

theorem continuousSuperquadraticGreenKernel_second_product_equation
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * secondProductForcing p γ a φ z) ∧
      (∫ z, Kern z * secondProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x) :=
  actualSuperquadraticGreenKernel_second_product_equation
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR φ

theorem continuousSuperquadraticGreenDistribution_both_product_equations
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Kdist (Lx φ) = (∫ x : Space (m+1), φ (x,x)) ∧
      Kdist (Ly φ) = ∫ x : Space (m+1), φ (x,x) :=
  actualSuperquadraticGreenDistribution_both_product_equations
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR φ

theorem continuousSuperquadraticGreenFirstOperatorDistribution_apply
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    continuousSuperquadraticGreenFirstOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR φ = Kdist (Lx φ) := rfl

theorem continuousSuperquadraticGreenSecondOperatorDistribution_apply
    (φ : 𝓓(kernelProductDomain Rstar hR,ℝ)) :
    continuousSuperquadraticGreenSecondOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR φ = Kdist (Ly φ) := rfl

theorem continuousSuperquadraticGreenDistribution_both_native_operator_equations :
    continuousSuperquadraticGreenFirstOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR = diagonalDistribution Rstar hR ∧
    continuousSuperquadraticGreenSecondOperatorDistribution
      D hp γ a hγ haCont Γ hΓ hΓne haR = diagonalDistribution Rstar hR :=
  actualSuperquadraticGreenDistribution_both_native_operator_equations
    D (bounds).lower (bounds).upper (bounds).radius hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos γ a
    (bounds).weight_measurable (bounds).field_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
    (bounds).weight_lower_point (bounds).weight_upper_point (bounds).field_upper_point
    haCont Γ hΓ hΓne γsmooth haR

end WeightedCalderon.SuperquadraticSource
