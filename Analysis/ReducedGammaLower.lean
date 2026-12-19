module

public import SupportingPlaneLowerLimit
public import WeightedCompactness

/-!
# Actual sharp lower bound for superquadratic Sobolev competitors

For every convergent sequence of actual bounded nonlinear Sobolev costs,
the actual weighted affine minimum is at most the cost limit. Weak
compactness, affine admissibility, critical-set support, the supporting
planes and test density are all discharged by proved theorems.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeightedCompletion

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem affine_minimum_le_cost_limit (C M ℓ : ℝ)
    (hp : 2 < p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (U : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (U n)) x) ∂μ.restrict Ω) ≤ M)
    (hcost : Tendsto (fun n => ∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (U n)) x) ∂μ.restrict Ω) atTop (𝓝 ℓ)) :
    ‖affineMinimizerMap C hp hC γ a hγm hγnonneg hγhi ha G‖ ^ 2 ≤ ℓ := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha
  let S := weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha
  let b : ℕ → Lp E (ENNReal.ofReal p) (μ.restrict Ω) :=
    fun n => G + DirichletGraph.vectorGradient (U n)
  let B : ℝ := Real.sqrt ((max 1 (p - 1) / (2 * lowerBregmanConstant p)) * M)
  obtain ⟨ξ, φ, hφ, _, hξclass, hξcritical, hweak⟩ :=
    exists_weighted_weak_subsequence_critical C M hp hC hM γ a hγm hγnonneg hγhi ha G τ hτne U hbound
  have hFi (n : ℕ) : Integrable
      (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) (μ.restrict Ω) :=
    secondRemainder_integrable_superquadratic p C (τ n) hp hC (hτne n) γ a
      (b n) hγm hγnonneg hγhi ha (Lp.memLp (b n))
  have hnorm : ∀ n, ‖T (b n)‖ ≤ B :=
    weighted_sequence_norm_bound C M hp hC hM γ a hγm hγnonneg hγhi ha τ hτne b hFi hbound
  have hcritical : ∀ᵐ x ∂μ.restrict Ω, a x = 0 → ξ x = 0 :=
    ae_imp_of_ae_restrict hξcritical
  have hlow : ‖ξ‖ ^ 2 ≤ ℓ := norm_sq_le_cost_limit C B ℓ hp hC γ a hγm hγnonneg hγhi hγpos ha
    (fun n => τ (φ n)) (fun n => hτne (φ n)) (hτ.comp hφ.tendsto_atTop)
    (fun n => b (φ n)) ξ (fun n => hnorm (φ n)) hweak hcritical (hcost.comp hφ.tendsto_atTop)
  have hminimal : ‖affineMinimizerMap C hp hC γ a hγm hγnonneg hγhi ha G‖ ≤ ‖ξ‖ :=
    (HilbertAffine.residualProjection_minimal S (T G) ξ hξclass).1
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hminimal).trans hlow

end WeightedCalderon.WeightedCompletion

end
