module

public import GreenProductEquation
public import SingularGreenRepresentation

/-!
# Actual first-variable product equation for the singular DJ Green distribution

The kernel, its joint local Lebesgue L1 bound and every column point-source
law are the previously constructed actual constrained inverse objects.
All analytic premises of the generic Fubini bridge are discharged here.
This proves the product distribution equation against every compact smooth
product test, including tests meeting the diagonal, for 1<p<2.

Dimension two is retained. The fixed background continuity on the original
closed domain and its smooth nonzero regular region remain explicit.
New assembly: Codex AI. Reuse: the attributed actual kernel proofs by
Codex AI and pinned Mathlib Fubini/Distribution.ofFun.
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

local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R
  (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)

theorem actualSingularGreenKernel_first_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * firstProductForcing p γ a φ z) ∧
      (∫ z, Kern z * firstProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x) := by
  exact first_product_green_equation_of_columns D.carrier R hR
    (hRreg.trans inter_subset_left) p γ a γregular haR noncritical Kern
    (actualSingularGreenKernel_locallyIntegrable_joint D hp hp2 γ a hγ haCont R hR hRreg haR)
    (actualSingularGreenKernel_point_source_columns D hp hp2 γ a hγ haCont R hR hRreg haR) φ

theorem actualSingularGreenDistribution_first_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (firstProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x) := by
  have h := actualSingularGreenKernel_first_product_equation
    D hp hp2 γ a hγ haCont R hR hRreg haR φ
  refine ⟨h.1,?_⟩
  rw [(actualSingularGreenDistribution_apply D hp hp2 γ a hγ haCont R hR hRreg haR
    (firstProductTestForcing R hR p γ a γregular haR noncritical φ)).2]
  exact h.2.2

end WeightedCalderon.SingularSource
