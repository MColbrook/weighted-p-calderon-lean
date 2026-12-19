module

public import LocalisedSupportingPlane
public import DenseWeightedTests
public import SuperquadraticIntegrability
public import WeightedGradientBound

/-!
# Actual superquadratic supporting-plane lower limit

The scalar costs are actual integrals of the exact nonlinear remainder.
The weakly convergent vectors are the actual square-root weighted fields.
The local strong Taylor coefficients and the regular-test density are
proved in imported modules. No liminf inequality is an input.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsFiniteMeasure μ]
  {p : ℝ}

theorem regular_test_le_cost_limit (C c δ M B ℓ : ℝ)
    (hp : 2 < p) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hM : 0 < M)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) μ)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → Lp E (ENNReal.ofReal p) μ) (ξ : Lp E 2 μ)
    (hbound : ∀ n, ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b n)‖ ≤ B)
    (hweak : ∀ V : Lp E 2 μ, Tendsto (fun n =>
      ⟪tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b n), V⟫_ℝ) atTop (𝓝 ⟪ξ, V⟫_ℝ))
    (hcost : Tendsto (fun n => ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) atTop (𝓝 ℓ))
    (v : Lp E (ENNReal.ofReal p) μ) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂μ, v x = 0 ∨ c ≤ γ x ∧ δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ M) :
    2 * ⟪ξ, tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha v⟫_ℝ -
      ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha v‖ ^ 2 ≤ ℓ := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha
  obtain ⟨F, G, hFae, hGae, hFlim⟩ := exists_L2_supporting_coefficients p c C δ M hp hc hC hδ hM
    γ a v hγm ha.aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable hγhi hv hwindow τ hτne hτ
  have hG : G = (2 : ℝ) • T v := by
    apply Lp.ext
    filter_upwards [hGae, Lp.coeFn_smul (2 : ℝ) (T v),
      coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha v] with x hGx hsmul hTx
    simp only [Pi.smul_apply] at hsmul
    rw [hGx, hsmul, hTx]
  have hpair := HilbertWeak.tendsto_inner_weak_strong (fun n => T (b n)) F ξ G B hbound hweak hFlim
  have hself : Tendsto (fun n => ⟪T v, F n⟫_ℝ) atTop (𝓝 ⟪T v, G⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      ((innerSL ℝ (T v)).continuous.tendsto G).comp hFlim
  have hγabs : ∀ᵐ x ∂μ, |γ x| ≤ C := by
    filter_upwards [hγnonneg, hγhi] with x hx hxC
    rwa [abs_of_nonneg hx]
  have hτNE : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτne⟩
  have hfixed := (tendsto_integral_secondRemainder_superquadratic p C hp hC γ a v
    hγm hγpos hγabs ha (Lp.memLp v)).comp hτNE
  rw [← norm_tensorSqrtLp_sq C hp hC γ a hγm hγnonneg hγhi ha v] at hfixed
  have hsum := hfixed.add (hpair.sub hself)
  have hvalue : ‖T v‖ ^ 2 + (⟪ξ, G⟫_ℝ - ⟪T v, G⟫_ℝ) =
      2 * ⟪ξ, T v⟫_ℝ - ‖T v‖ ^ 2 := by
    rw [hG, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hlower : ∀ᶠ n in atTop,
      (∫ x, secondRemainder p (γ x) (τ n) (a x) (v x) ∂μ) +
        (⟪T (b n), F n⟫_ℝ - ⟪T v, F n⟫_ℝ) ≤
          ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ := by
    filter_upwards [hFae] with n hn
    have hFi := secondRemainder_integrable_superquadratic p C (τ n) hp hC (hτne n)
      γ a (b n) hγm hγnonneg hγhi ha (Lp.memLp (b n))
    have hvi := secondRemainder_integrable_superquadratic p C (τ n) hp hC (hτne n)
      γ a v hγm hγnonneg hγhi ha (Lp.memLp v)
    have hpi := L2.integrable_inner (𝕜 := ℝ) (T (b n) - T v) (F n)
    have hpoint : ∀ᵐ x ∂μ,
        secondRemainder p (γ x) (τ n) (a x) (v x) +
          ⟪(T (b n) - T v) x, F n x⟫_ℝ ≤ secondRemainder p (γ x) (τ n) (a x) (b n x) := by
      filter_upwards [hγpos, hwindow, hn, Lp.coeFn_sub (T (b n)) (T v),
        coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b n),
        coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha v]
        with x hγx hwx hFx hsub hbx hvx
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hbx, hvx, ← map_sub, hFx]
      by_cases hax : a x ≠ 0
      · exact secondRemainder_weighted_supporting_plane p (γ x) (τ n) (by linarith)
          hγx (hτne n) (a x) (b n x) (v x) hax
      · have ha0 : a x = 0 := not_ne_iff.mp hax
        have hv0 : v x = 0 := by
          rcases hwx with hv0 | ⟨_, halo, _⟩
          · exact hv0
          · rw [ha0, norm_zero] at halo
            linarith
        rw [hv0, secondRemainder_zero, weightedRemainderGradient,
          secondRemainderGradient_zero, map_zero, inner_zero_right, add_zero]
        exact secondRemainder_nonneg p (γ x) (τ n) (by linarith) hγx _ _
    have hi := integral_mono_ae (hvi.add hpi) hFi hpoint
    simp only [Pi.add_apply] at hi
    rw [integral_add hvi hpi, ← L2.inner_def, inner_sub_left] at hi
    exact hi
  rw [hvalue] at hsum
  exact le_of_tendsto_of_tendsto hsum hcost hlower

/-- The sharp actual nonlinear cost lower limit at every actual weak
weighted limit supported on the actual critical-set complement. -/
theorem norm_sq_le_cost_limit (C B ℓ : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : X → ℝ) (a : X → E) (hγm : AEStronglyMeasurable γ μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) μ)
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (b : ℕ → Lp E (ENNReal.ofReal p) μ) (ξ : Lp E 2 μ)
    (hbound : ∀ n, ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b n)‖ ≤ B)
    (hweak : ∀ V : Lp E 2 μ, Tendsto (fun n =>
      ⟪tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha (b n), V⟫_ℝ) atTop (𝓝 ⟪ξ, V⟫_ℝ))
    (hcritical : ∀ᵐ x ∂μ, a x = 0 → ξ x = 0)
    (hcost : Tendsto (fun n => ∫ x, secondRemainder p (γ x) (τ n) (a x) (b n x) ∂μ) atTop (𝓝 ℓ)) :
    ‖ξ‖ ^ 2 ≤ ℓ := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγhi ha
  obtain ⟨v, δ, M, hpos, hv, hwindow, hvlim⟩ :=
    exists_dense_regular_tests C hp hC γ a hγm hγnonneg hγhi hγpos ha ξ hcritical
  have htest (j : ℕ) : 2 * ⟪ξ, T (v j)⟫_ℝ - ‖T (v j)‖ ^ 2 ≤ ℓ :=
    regular_test_le_cost_limit C (δ j) (δ j) (M j) B ℓ hp hC (hpos j).1 (hpos j).1 (hpos j).2
      γ a hγm hγnonneg hγhi hγpos ha τ hτne hτ b ξ hbound hweak hcost (v j) (hv j) (hwindow j)
  have hinner : Tendsto (fun j => ⟪ξ, T (v j)⟫_ℝ) atTop (𝓝 ⟪ξ, ξ⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      ((innerSL ℝ ξ).continuous.tendsto ξ).comp hvlim
  have hlim := (hinner.const_mul 2).sub (hvlim.norm.pow 2)
  have hvalue : 2 * ⟪ξ, ξ⟫_ℝ - ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [hvalue] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall htest)

end WeightedCalderon

end
