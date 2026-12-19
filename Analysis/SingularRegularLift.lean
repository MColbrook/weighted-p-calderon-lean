module

public import SingularReducedQuadratic

/-! A bounded genuine Lp lift supported where the actual background is bounded
away from zero has finite literal quadratic energy and the exact critical-set
constraint. Thus nonemptiness is derived from a concrete regular lift. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem zero_admissible_of_regular_lift (C δ M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hC : 0 ≤ C) (hδ : 0 < δ) (hM : 0 < M)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hGbound : ∀ᵐ x ∂μ.restrict Ω, ‖G x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂μ.restrict Ω, G x = 0 ∨ δ ≤ ‖a x‖) :
    IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) μ Ω) := by
  have hcritical : ∀ᵐ x ∂μ.restrict Ω, a x = 0 → G x = 0 := by
    filter_upwards [hwindow] with x hx hax
    rcases hx with hG0 | halo
    · exact hG0
    · rw [hax, norm_zero] at halo
      linarith
  have hweighted := integrable_singular_regular_test_weight p C δ M hp2 hC hδ hM
    γ a G hγm ham (Lp.memLp G).aestronglyMeasurable hγnonneg hγhi hGbound hwindow
  have hQi := quadratic_integrable_of_weighted_density p hp γ a G hγm ham
    (Lp.memLp G).aestronglyMeasurable hγnonneg hcritical hweighted
  simpa only [IsAdmissible, map_zero, add_zero] using And.intro hcritical hQi

end WeightedCalderon.SingularRecovery

end
