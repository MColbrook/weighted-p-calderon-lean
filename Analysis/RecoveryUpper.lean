module

public import WeightedGradientCompletion
public import WeightedGradientBound
public import SuperquadraticIntegrability

/-!
# Actual superquadratic recovery upper bound

The nonlinear reduced cost below is the actual infimum of integrals of the
exact second remainder over the actual zero-trace Sobolev graph. Each
integral is proved genuinely integrable. The recovery sequence comes from
the actual weighted-gradient closure, and its fixed-competitor limits are
the proved dominated-convergence limits. No recovery or upper-limit
conclusion is supplied as a hypothesis of the final theorem.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Recovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

theorem eventual_upper_of_recovery {T : Type*} (l : Filter T) (F : T → ℝ)
    (G : ℕ → T → ℝ) (Q : ℕ → ℝ) (A : ℝ)
    (hdom : ∀ j, ∀ᶠ t in l, F t ≤ G j t)
    (hlim : ∀ j, Tendsto (G j) l (𝓝 (Q j))) (hQ : Tendsto Q atTop (𝓝 A))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in l, F t < A + ε := by
  have hQsmall := hQ.eventually (eventually_lt_nhds (show A < A + ε by linarith))
  obtain ⟨j, hj⟩ := hQsmall.exists
  have hGsmall := (hlim j).eventually (eventually_lt_nhds hj)
  filter_upwards [hdom j, hGsmall] with t ht ht'
  exact lt_of_le_of_lt ht ht'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual nonlinear remainder cost of one actual Sobolev graph competitor. -/
def competitorCost (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U : W1p0 (ENNReal.ofReal p) μ Ω) (t : ℝ) : ℝ :=
  ∫ x, secondRemainder p (γ x) t (a x) ((G + DirichletGraph.vectorGradient U) x) ∂μ.restrict Ω

/-- The actual infimum over the actual zero-trace Sobolev graph. -/
def reducedRemainderCost (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (t : ℝ) : ℝ :=
  ⨅ U : W1p0 (ENNReal.ofReal p) μ Ω, competitorCost γ a G U t

theorem competitorCost_integrable (C t : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (ht : t ≠ 0)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    Integrable (fun x => secondRemainder p (γ x) t (a x)
      ((G + DirichletGraph.vectorGradient U) x)) (μ.restrict Ω) :=
  secondRemainder_integrable_superquadratic p C t hp hC ht γ a _ hγm hγnonneg hγC ha (Lp.memLp _)

theorem competitorCost_nonneg (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (U : W1p0 (ENNReal.ofReal p) μ Ω) (t : ℝ) :
    0 ≤ competitorCost γ a G U t := by
  apply integral_nonneg_of_ae
  filter_upwards [hγnonneg] with x hx
  exact secondRemainder_nonneg_of_nonneg p (γ x) t hp hx _ _

theorem reducedRemainderCost_le (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (U : W1p0 (ENNReal.ofReal p) μ Ω) (t : ℝ) :
    reducedRemainderCost γ a G t ≤ competitorCost γ a G U t := by
  have hbb : BddBelow (Set.range (fun V : W1p0 (ENNReal.ofReal p) μ Ω => competitorCost γ a G V t)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨V, rfl⟩
    exact competitorCost_nonneg hp γ a hγnonneg G V t
  exact ciInf_le hbb U

theorem reducedRemainderCost_nonneg (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (t : ℝ) :
    0 ≤ reducedRemainderCost γ a G t := by
  apply le_ciInf
  intro U
  exact competitorCost_nonneg hp γ a hγnonneg G U t

theorem tendsto_competitorCost (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    Tendsto (competitorCost γ a G U) (𝓝[≠] 0)
      (𝓝 (‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
        (G + DirichletGraph.vectorGradient U)‖ ^ 2)) := by
  have hγabs : ∀ᵐ x ∂μ.restrict Ω, |γ x| ≤ C := by
    filter_upwards [hγnonneg, hγC] with x hx hxC
    rwa [abs_of_nonneg hx]
  let B : Lp E (ENNReal.ofReal p) (μ.restrict Ω) := G + DirichletGraph.vectorGradient U
  have hlim := tendsto_integral_secondRemainder_superquadratic p C hp hC γ a
    (B : E → E) hγm hγpos hγabs ha (Lp.memLp B)
  rw [← norm_tensorSqrtLp_sq C hp hC γ a hγm hγnonneg hγC ha B] at hlim
  exact hlim

/-- The full superquadratic recovery upper bound for the actual nonlinear
Sobolev infimum, with the actual weighted affine minimum on the right. -/
theorem reducedRemainder_eventual_upper (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, reducedRemainderCost γ a G t <
      ‖WeightedCompletion.affineMinimizerMap C hp hC γ a hγm hγnonneg hγC ha G‖ ^ 2 + ε := by
  obtain ⟨U, _, hQ⟩ := WeightedCompletion.exists_weighted_recovery_sequence C hp hC γ a
    hγm hγnonneg hγC ha G
  apply eventual_upper_of_recovery (𝓝[≠] 0) (reducedRemainderCost γ a G)
    (fun j => competitorCost γ a G (U j))
    (fun j => ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
      (G + DirichletGraph.vectorGradient (U j))‖ ^ 2) _ _ _ hQ ε hε
  · intro j
    exact Filter.Eventually.of_forall fun t => reducedRemainderCost_le (by linarith) γ a hγnonneg G (U j) t
  · exact fun j => tendsto_competitorCost C hp hC γ a hγm hγnonneg hγC hγpos ha G (U j)

end WeightedCalderon.Recovery

end
