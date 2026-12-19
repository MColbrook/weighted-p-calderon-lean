module

public import SingularGraphCompactness
public import WeakLpCriticalSupport

/-!
# Actual singular weak limits with the exact critical-set constraint

The zero-trace graph weak limit is extracted from actual bounded nonlinear
costs. Its affine gradient vanishes on the literal critical set {a=0},
by the proved strong critical-set decay and bounded-linear weak tests.
No uniform perturbed-gradient estimate is assumed. The conclusion at this
stage is actual weak Lp compactness; an H1 conclusion is not asserted here.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularCompactness

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_graph_weak_limit_critical_zero (c M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hΩ : μ Ω ≠ ∞)
    (hΩb : Bornology.IsBounded Ω) (γ : E → ℝ) (a : E → E)
    (hγ : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ1 : ∀ n, |τ n| ≤ 1) (hτ : Tendsto τ atTop (𝓝 0))
    (V : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (V n)) x)) (μ.restrict Ω))
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (V n)) x) ∂μ.restrict Ω) ≤ M) :
    ∃ (W : W1p0 (ENNReal.ofReal p) μ Ω) (U : Ultrafilter ℕ),
      (U : Filter ℕ) ≤ atTop ∧
      (fun x => (G + DirichletGraph.vectorGradient W) x) =ᵐ[(μ.restrict Ω).restrict {x | a x = 0}]
        (fun _ => (0 : E)) ∧
      ∀ ell : StrongDual ℝ (Lp E (ENNReal.ofReal p) (μ.restrict Ω)),
        Tendsto (fun n => ell (G + DirichletGraph.vectorGradient (V n))) (U : Filter ℕ)
          (𝓝 (ell (G + DirichletGraph.vectorGradient W))) := by
  obtain ⟨W, U, hU, hweak⟩ := exists_graph_weak_limit_of_bounded_cost c M hp hp2 hc hΩ hΩb
    γ a hγ ha G τ hτne hτ1 V hFi hbound
  have hzero := WeakLpSupport.critical_zero_of_costs_and_weak_limit (l := (U : Filter ℕ)) c M hp hp2 hc γ a
    {x | a x = 0} hγ (ae_zero_on_criticalSet a ha.aestronglyMeasurable) τ hτne hτ
      (fun n => G + DirichletGraph.vectorGradient (V n)) (G + DirichletGraph.vectorGradient W)
        hU hweak hFi hbound
  exact ⟨W, U, hU, hzero, hweak⟩

end WeightedCalderon.SingularCompactness

end
