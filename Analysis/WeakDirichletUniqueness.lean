module

public import PoincareLp

/-!
# Uniqueness of actual weak Dirichlet solutions for every real p>1

The solution, weak gradient, restricted Lebesgue integrals and zero-trace
closure are the actual objects in WeakProblem. Strict flux monotonicity gives
equal gradients a.e.; the proved zero-trace Poincare consequence gives equal
values a.e. No existence, uniqueness or Poincare result is an assumed field.

This verifies the uniqueness step for the quotient-trace weak problem.
Geometric fractional-boundary trace identification and forward existence
remain separate obligations.
-/

@[expose] public section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

/-- Full uniqueness of the weak Sobolev solution and its weak gradient,
under a.e. positivity of the weight and actual equality of quotient traces.
Every real p>1 is retained in the n>=2 range of the named PDE results. -/
theorem weakDirichlet_unique_ae {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution D.carrier p γ u g) (hv : IsWeakSolution D.carrier p γ v h)
    (htrace : SameTrace D.carrier p u v g h)
    (hγ : ∀ᵐ x ∂domainMeasure D.carrier, 0 < γ x) :
    u =ᵐ[domainMeasure D.carrier] v ∧ g =ᵐ[domainMeasure D.carrier] h := by
  have hgrad := weakSolutions_gradient_unique_ae hu hv htrace hγ
  have hdiff : (fun x => g x - h x) =ᵐ[domainMeasure D.carrier] 0 := by
    filter_upwards [hgrad] with x hx
    simp [hx]
  have hvalue := hasZeroTrace_eq_zero_of_gradient_zero D hn p hu.1 htrace hdiff
  refine ⟨?_, hgrad⟩
  filter_upwards [hvalue] with x hx
  exact sub_eq_zero.mp hx

/-- The uniqueness statement under exactly the manuscript's smooth positive
weight/domain hypotheses and the actual weak quotient-trace condition. -/
theorem weakDirichlet_unique_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u v : Space n → ℝ} {g h : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g) (hv : IsWeakSolution D.carrier p γ v h)
    (htrace : SameTrace D.carrier p u v g h) :
    u =ᵐ[domainMeasure D.carrier] v ∧ g =ᵐ[domainMeasure D.carrier] h := by
  apply weakDirichlet_unique_ae D hn hu hv htrace
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact hγ.2 x (subset_closure hx)

end WeightedCalderon.WeakProblem
