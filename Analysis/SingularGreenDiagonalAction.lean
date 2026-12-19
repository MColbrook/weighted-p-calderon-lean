module

public import SingularGreenProductEquations
public import DiagonalDistribution

/-!
# Literal native distribution equalities for both DJ product operators

The operator distributions have the actual actions K(L_x phi) and K(L_y phi).
The previously proved actual product equations show those actions equal the
independently constructed Lebesgue diagonal distribution. These equalities
prove their linearity and continuity, rather than assuming either property.
No regularity or Green-equation certificate is a new premise.

This is the singular 1<p<2 branch on the actual regular set, with the original
fixed-background assumptions. Dimension two is retained.
New assembly: Codex AI. All preceding attributed proof reuse is retained.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.SingularSource

open MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)

local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R
  (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "Kdist" => actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "Lx" => firstProductTestForcing R hR p γ a γregular haR noncritical
local notation "Ly" => secondProductTestForcing R hR p γ a γregular haR noncritical
local notation "Diag" => diagonalDistribution R hR

theorem actualSingularGreenDistribution_product_actions_eq_diagonal
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Kdist (Lx φ) = Diag φ ∧ Kdist (Ly φ) = Diag φ := by
  have h := actualSingularGreenDistribution_both_product_equations
    D hp hp2 γ a hγ haCont R hR hRreg haR φ
  rw [(diagonalDistribution_apply R hR φ).2]
  exact ⟨h.2.1,h.2.2⟩

def actualSingularGreenFirstOperatorDistribution :
    Distribution (kernelProductDomain R hR) ℝ ⊤ where
  toFun φ := Kdist (Lx φ)
  map_add' φ ψ := by
    rw [(actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR (φ+ψ)).1,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).1,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR ψ).1]
    exact (Diag).map_add φ ψ
  map_smul' c φ := by
    rw [(actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR (c • φ)).1,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).1]
    exact (Diag).map_smul c φ
  cont := by
    have heq : (fun φ => Kdist (Lx φ)) = fun φ => Diag φ :=
      funext fun φ => (actualSingularGreenDistribution_product_actions_eq_diagonal
        D hp hp2 γ a hγ haCont R hR hRreg haR φ).1
    rw [heq]
    exact (Diag).continuous

def actualSingularGreenSecondOperatorDistribution :
    Distribution (kernelProductDomain R hR) ℝ ⊤ where
  toFun φ := Kdist (Ly φ)
  map_add' φ ψ := by
    rw [(actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR (φ+ψ)).2,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).2,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR ψ).2]
    exact (Diag).map_add φ ψ
  map_smul' c φ := by
    rw [(actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR (c • φ)).2,
      (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).2]
    exact (Diag).map_smul c φ
  cont := by
    have heq : (fun φ => Kdist (Ly φ)) = fun φ => Diag φ :=
      funext fun φ => (actualSingularGreenDistribution_product_actions_eq_diagonal
        D hp hp2 γ a hγ haCont R hR hRreg haR φ).2
    rw [heq]
    exact (Diag).continuous

theorem actualSingularGreenDistribution_both_native_operator_equations :
    actualSingularGreenFirstOperatorDistribution D hp hp2 γ a hγ haCont R hR hRreg haR =
      Diag ∧
    actualSingularGreenSecondOperatorDistribution D hp hp2 γ a hγ haCont R hR hRreg haR =
      Diag := by
  constructor
  · ext φ
    exact (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).1
  · ext φ
    exact (actualSingularGreenDistribution_product_actions_eq_diagonal
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).2

end WeightedCalderon.SingularSource
