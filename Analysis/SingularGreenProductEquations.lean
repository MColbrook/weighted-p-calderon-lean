module

public import SingularGreenProductEquation
public import GreenProductTranspose

/-!
# Both product-distribution equations of the actual singular Green kernel

For every genuine compact smooth product test, L_x K = L_y K = delta_diag
as literal distribution actions. The diagonal functional is the actual
Lebesgue integral of phi(x,x). Every kernel/forcing integral is integrable.
There is no tensor-test density premise or desired Green-equation certificate.
The actual fixed-background assumptions and 1<p<2 range remain explicit;
dimension two is retained.
New assembly: Codex AI. The independently reviewed actual constrained
kernel, symmetry, joint L1 and point laws are reused with attribution.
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

theorem actualSingularGreenKernel_second_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      Integrable (fun z => Kern z * secondProductForcing p γ a φ z) ∧
      (∫ z, Kern z * secondProductForcing p γ a φ z) =
        ∫ x : Space (m+1), φ (x,x) := by
  exact second_product_green_equation_of_symmetric_columns D.carrier R hR
    (hRreg.trans inter_subset_left) p γ a γregular haR noncritical Kern
    (actualSingularGreenKernel_locallyIntegrable_joint D hp hp2 γ a hγ haCont R hR hRreg haR)
    (actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR)
    (actualSingularGreenKernel_point_source_columns D hp hp2 γ a hγ haCont R hR hRreg haR) φ

theorem actualSingularGreenDistribution_second_product_equation
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (secondProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x) := by
  have h := actualSingularGreenKernel_second_product_equation
    D hp hp2 γ a hγ haCont R hR hRreg haR φ
  refine ⟨h.1,?_⟩
  rw [(actualSingularGreenDistribution_apply D hp hp2 γ a hγ haCont R hR hRreg haR
    (secondProductTestForcing R hR p γ a γregular haR noncritical φ)).2]
  exact h.2.2

theorem actualSingularGreenDistribution_both_product_equations
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space (m+1) => φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (firstProductTestForcing R hR p γ a γregular haR noncritical φ) =
          (∫ x : Space (m+1), φ (x,x)) ∧
      actualSingularGreenDistribution D hp hp2 γ a hγ haCont R hR hRreg haR
        (secondProductTestForcing R hR p γ a γregular haR noncritical φ) =
          ∫ x : Space (m+1), φ (x,x) :=
  ⟨(actualSingularGreenDistribution_first_product_equation
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).1,
   (actualSingularGreenDistribution_first_product_equation
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).2,
   (actualSingularGreenDistribution_second_product_equation
      D hp hp2 γ a hγ haCont R hR hRreg haR φ).2⟩

end WeightedCalderon.SingularSource
