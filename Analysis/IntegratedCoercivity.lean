module

public import WeightedGradientBound
public import RemainderCoercivity

/-!
# Actual weighted L2 bounds for second-remainder minimisers

The pointwise Bregman lower bound controls the norm of the actual weighted
L2 vector. Integrating gives a proved bound on the actual minimiser
sequence from a bound on its actual nonlinear remainder costs. No weak
compactness or convergence conclusion is supplied as a hypothesis.
-/

@[expose] public section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual tensor quadratic density is controlled by the exact nonlinear
second remainder, uniformly in every nonzero parameter for `p>2`. -/
theorem quadratic_le_secondRemainder (p γ t : ℝ) (hp : 2 < p) (hγ : 0 ≤ γ)
    (ht : t ≠ 0) (a b : E) :
    ⟪b, fluxDerivative p γ a b⟫_ℝ ≤
      (max 1 (p - 1) / (2 * lowerBregmanConstant p)) * secondRemainder p γ t a b := by
  have hp1 : 1 < p := by linarith
  have hc : 0 < lowerBregmanConstant p := lowerBregmanConstant_pos p hp1
  have hK : 0 ≤ max 1 (p - 1) := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have hupper : ⟪b, fluxDerivative p γ a b⟫_ℝ ≤
      (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖b‖ ^ 2 := by
    by_cases ha : a = 0
    · subst a
      rw [fluxDerivative_at_zero p γ hp, inner_zero_right]
      positivity
    · exact (fluxDerivative_bounds p γ hγ a b ha).2
  have hlower := secondRemainder_lower_superquadratic p γ t hp hγ ht a b
  have hfactor : 0 ≤ max 1 (p - 1) / (2 * lowerBregmanConstant p) :=
    div_nonneg hK (mul_pos (by norm_num) hc).le
  calc
    _ ≤ (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖b‖ ^ 2 := hupper
    _ = (max 1 (p - 1) / (2 * lowerBregmanConstant p)) *
        (2 * γ * lowerBregmanConstant p * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2) := by
      field_simp [ne_of_gt hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower hfactor

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p : ℝ}

/-- A genuine integrated coercivity bound for the actual weighted L2 norm.
Integrability of the quadratic density is proved from the Lp data. -/
theorem weighted_norm_sq_le_remainder (C t : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (ht : t ≠ 0)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (G : Lp E (ENNReal.ofReal p) μ)
    (hF : Integrable (fun x => secondRemainder p (γ x) t (a x) (G x)) μ) :
    ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G‖ ^ 2 ≤
      (max 1 (p - 1) / (2 * lowerBregmanConstant p)) *
        (∫ x, secondRemainder p (γ x) t (a x) (G x) ∂μ) := by
  have hQi := quadraticDensity_integrable_from_memLp C hp hC γ a hγm hγnonneg hγC ha G
  have hpoint : ∀ᵐ x ∂μ, ⟪G x, fluxDerivative p (γ x) (a x) (G x)⟫_ℝ ≤
      (max 1 (p - 1) / (2 * lowerBregmanConstant p)) *
        secondRemainder p (γ x) t (a x) (G x) := by
    filter_upwards [hγnonneg] with x hx
    exact quadratic_le_secondRemainder p (γ x) t hp hx ht (a x) (G x)
  have h := integral_mono_ae hQi
    (hF.const_mul (max 1 (p - 1) / (2 * lowerBregmanConstant p))) hpoint
  rw [integral_const_mul] at h
  rw [norm_tensorSqrtLp_sq C hp hC γ a hγm hγnonneg hγC ha G]
  exact h

/-- Bounded actual nonlinear costs yield a uniform actual weighted L2
bound, with an explicit finite radius suitable for weak compactness. -/
theorem weighted_sequence_norm_bound (C M : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ≠ 0)
    (G : ℕ → Lp E (ENNReal.ofReal p) μ)
    (hF : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (G n x)) μ)
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x) (G n x) ∂μ) ≤ M) :
    ∀ n, ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha (G n)‖ ≤
      Real.sqrt ((max 1 (p - 1) / (2 * lowerBregmanConstant p)) * M) := by
  have hcp : 0 < lowerBregmanConstant p := lowerBregmanConstant_pos p (by linarith)
  have hfactor : 0 ≤ max 1 (p - 1) / (2 * lowerBregmanConstant p) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))
      (mul_pos (by norm_num) hcp).le
  intro n
  have h := (weighted_norm_sq_le_remainder C (τ n) hp hC (hτ n) γ a hγm hγnonneg hγC ha
    (G n) (hF n)).trans (mul_le_mul_of_nonneg_left (hbound n) hfactor)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hfactor hM)]
  exact h

end WeightedCalderon
