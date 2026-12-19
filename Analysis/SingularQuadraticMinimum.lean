module

public import SingularReducedEnergyLimit

/-! Actual attainment of the singular Sobolev quadratic minimum. The genuine
parameter sequence and the proved reduced-cost limit give an actual affine
finite-energy minimiser. Identification with the manuscript's H₀¹ class
remains a separate explicit regularity bridge. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_quadratic_minimizer (c C : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hC : 0 ≤ C) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγlo : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (hex : ∃ V, IsAdmissible γ a G V) :
    ∃ V : W1p0 (ENNReal.ofReal p) μ Ω,
      IsAdmissible γ a G V ∧ quadraticCost γ a G V = reducedQuadraticCost γ a G := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let τ : ℕ → ℝ := fun n => (R n)⁻¹
  have hRpos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hτne (n : ℕ) : τ n ≠ 0 := (inv_pos.mpr (hRpos n)).ne'
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [R]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
  have hτNE : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτne⟩
  have hlim := tendsto_reducedRemainderCost_singular c C hp hp2 hc hC hΩb γ a hγm hγlo hγhi ha G hex
  obtain ⟨V, hV, hVle⟩ := exists_admissible_le_reduced_cost_cluster c C (reducedQuadraticCost γ a G)
    hp hp2 hc hC hΩb γ a hγm hγlo hγhi ha G τ hτne hτ (hlim.comp hτNE)
  refine ⟨V, hV, le_antisymm hVle ?_⟩
  exact reducedQuadraticCost_le hp γ a (hγlo.mono fun _ hx => (lt_of_lt_of_le hc hx).le) G V hV

end WeightedCalderon.SingularRecovery

end
