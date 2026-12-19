module

public import HilbertWeakCompactness
public import IntegratedCoercivity
public import WeightedGradientCompletion
public import SuperquadraticIntegrability
public import CriticalSupport

/-!
# Actual weak compactness of cost-bounded weighted Sobolev competitors

The vectors are actual `A^(1/2)(G+∇U_n)` in the actual L2 space.
Their norm bound follows from the actual nonlinear second remainder.
Weak subsequence extraction and preservation of the actual affine closed
class are proved; neither conclusion is an analytic premise.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeightedCompletion

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual weakly convergent weighted-gradient subsequences, with the
actual affine trace class preserved. Integrability is derived from Lp data. -/
theorem exists_weighted_weak_subsequence (C M : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≠ 0) (U : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (U n)) x) ∂μ.restrict Ω) ≤ M) :
    ∃ (ξ : Lp E 2 (μ.restrict Ω)) (φ : ℕ → ℕ), StrictMono φ ∧
      ‖ξ‖ ≤ Real.sqrt ((max 1 (p - 1) / (2 * lowerBregmanConstant p)) * M) ∧
      ξ - tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
        weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha ∧
      ∀ V : Lp E 2 (μ.restrict Ω),
        Tendsto (fun n => ⟪tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
          (G + DirichletGraph.vectorGradient (U (φ n))), V⟫_ℝ) atTop (𝓝 ⟪ξ, V⟫_ℝ) := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
  let S := weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha
  let B : ℕ → Lp E (ENNReal.ofReal p) (μ.restrict Ω) :=
    fun n => G + DirichletGraph.vectorGradient (U n)
  let X : ℕ → Lp E 2 (μ.restrict Ω) := fun n => T (B n)
  have hFi (n : ℕ) : Integrable
      (fun x => secondRemainder p (γ x) (τ n) (a x) (B n x)) (μ.restrict Ω) :=
    secondRemainder_integrable_superquadratic p C (τ n) hp hC (hτ n) γ a
      (B n : E → E) hγm hγnonneg hγC ha (Lp.memLp (B n))
  have hXnorm := weighted_sequence_norm_bound C M hp hC hM γ a hγm hγnonneg hγC ha τ hτ B hFi hbound
  obtain ⟨ξ, φ, hφ, hξnorm, hlim⟩ := HilbertWeak.exists_inner_subsequence_general X
    (Real.sqrt ((max 1 (p - 1) / (2 * lowerBregmanConstant p)) * M)) hXnorm
  have hmem (n : ℕ) : X n - T G ∈ S := by
    change T (G + DirichletGraph.vectorGradient (U n)) - T G ∈ S
    rw [map_add, add_sub_cancel_left]
    exact weightedGradient_mem_closure C hp hC γ a hγm hγnonneg hγC ha (U n)
  have hξclass := HilbertWeak.inner_limit_mem_affine S (T G) ξ (fun n => X (φ n))
    (fun n => hmem (φ n)) hlim
  exact ⟨ξ, φ, hφ, hξnorm, hξclass, hlim⟩

/-- The source's actual superquadratic weak compactness conclusion also
includes vanishing on the actual critical set; this is derived from the
closed restriction kernel, not added as a constraint on the limit. -/
theorem exists_weighted_weak_subsequence_critical (C M : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≠ 0) (U : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (U n)) x) ∂μ.restrict Ω) ≤ M) :
    ∃ (ξ : Lp E 2 (μ.restrict Ω)) (φ : ℕ → ℕ), StrictMono φ ∧
      ‖ξ‖ ≤ Real.sqrt ((max 1 (p - 1) / (2 * lowerBregmanConstant p)) * M) ∧
      ξ - tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
        weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha ∧
      ξ =ᵐ[(μ.restrict Ω).restrict {x | a x = 0}] (fun _ => (0 : E)) ∧
      ∀ V : Lp E 2 (μ.restrict Ω),
        Tendsto (fun n => ⟪tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
          (G + DirichletGraph.vectorGradient (U (φ n))), V⟫_ℝ) atTop (𝓝 ⟪ξ, V⟫_ℝ) := by
  obtain ⟨ξ, φ, hφ, hξnorm, hξclass, hlim⟩ :=
    exists_weighted_weak_subsequence C M hp hC hM γ a hγm hγnonneg hγC ha G τ hτ U hbound
  exact ⟨ξ, φ, hφ, hξnorm, hξclass,
    affine_weighted_vanishes_critical C hp hC γ a hγm hγnonneg hγC ha _
      (ae_zero_on_criticalSet a ha.aestronglyMeasurable) G ξ hξclass, hlim⟩

end WeightedCalderon.WeightedCompletion

end
