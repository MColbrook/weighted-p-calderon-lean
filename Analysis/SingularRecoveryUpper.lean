module

public import SingularReducedQuadratic

/-!
# Actual singular recovery upper bound

Every finite-quadratic-energy affine W₀^(1,p) competitor is a genuine
nonlinear competitor, with actual integrability and the literal critical-set
constraint. The fixed-competitor dominated-convergence theorem gives the
sharp upper bound for the actual Sobolev infimum. The quadratic competitor
class is defined in `SingularReducedQuadratic`, not supplied as an assumed
limit or minimum theorem.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem tendsto_competitorCost_singular (hp : 1 < p) (hp2 : p < 2)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x) (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (hV : IsAdmissible γ a G V) :
    Tendsto (Recovery.competitorCost γ a G V) (𝓝[≠] 0) (𝓝 (quadraticCost γ a G V)) := by
  exact tendsto_integral_secondRemainder_singular_of_quadratic p hp hp2 γ a _
    hγm ham (Lp.memLp (G + DirichletGraph.vectorGradient V)).aestronglyMeasurable hγpos hV.1 hV.2

theorem reducedRemainder_singular_eventual_upper (hp : 1 < p) (hp2 : p < 2)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x) (ham : AEStronglyMeasurable a (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hex : ∃ V, IsAdmissible γ a G V) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      Recovery.reducedRemainderCost γ a G t < reducedQuadraticCost γ a G + ε := by
  obtain ⟨V₀, hV₀⟩ := hex
  let _ : Nonempty {V : W1p0 (ENNReal.ofReal p) μ Ω // IsAdmissible γ a G V} := ⟨⟨V₀, hV₀⟩⟩
  have hlt : reducedQuadraticCost γ a G < reducedQuadraticCost γ a G + ε := by linarith
  obtain ⟨V, hVlt⟩ := exists_lt_of_ciInf_lt hlt
  have hlim := tendsto_competitorCost_singular hp hp2 γ a hγm hγpos ham G V.1 V.2
  filter_upwards [hlim.eventually (eventually_lt_nhds hVlt)] with t ht
  exact lt_of_le_of_lt (Recovery.reducedRemainderCost_le hp γ a
    (hγpos.mono fun _ hx => hx.le) G V.1 t) ht

end WeightedCalderon.SingularRecovery

end
