module

public import SingularCriticalCompactness
public import SingularQuadraticLower
public import AllpRemainderIntegrability
public import RecoveryUpper

/-!
# Actual singular quadratic competitors in the Sobolev trace class

The domain consists of actual affine W₀^(1,p) gradients with their literal
critical-set constraint and genuinely integrable quadratic density. Actual
bounded nonlinear costs produce a member of this domain and the sharp
quadratic lower bound. This does not identify this domain with the paper's
H₀¹ formulation; that additional regularity bridge remains separate.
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

def quadraticCost (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) : ℝ :=
  ∫ x, ⟪(G + DirichletGraph.vectorGradient V) x,
    fluxDerivative p (γ x) (a x) ((G + DirichletGraph.vectorGradient V) x)⟫_ℝ ∂μ.restrict Ω

def IsAdmissible (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) : Prop :=
  (∀ᵐ x ∂μ.restrict Ω, a x = 0 → (G + DirichletGraph.vectorGradient V) x = 0) ∧
  Integrable (fun x => ⟪(G + DirichletGraph.vectorGradient V) x,
    fluxDerivative p (γ x) (a x) ((G + DirichletGraph.vectorGradient V) x)⟫_ℝ) (μ.restrict Ω)

def reducedQuadraticCost (γ : E → ℝ) (a : E → E)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) : ℝ :=
  ⨅ V : {V : W1p0 (ENNReal.ofReal p) μ Ω // IsAdmissible γ a G V}, quadraticCost γ a G V.1

theorem quadraticCost_nonneg (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγ : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (hV : IsAdmissible γ a G V) :
    0 ≤ quadraticCost γ a G V := by
  apply integral_nonneg_of_ae
  filter_upwards [hγ, hV.1] with x hx hcx
  exact quadratic_nonneg_on_critical_zero p (γ x) hp hx _ _ hcx

theorem reducedQuadraticCost_le (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγ : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (hV : IsAdmissible γ a G V) :
    reducedQuadraticCost γ a G ≤ quadraticCost γ a G V := by
  have hbb : BddBelow (Set.range (fun W : {V : W1p0 (ENNReal.ofReal p) μ Ω // IsAdmissible γ a G V} =>
      quadraticCost γ a G W.1)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨W, rfl⟩
    exact quadraticCost_nonneg hp γ a hγ G W.1 W.2
  exact ciInf_le hbb ⟨V, hV⟩

theorem reducedQuadraticCost_nonneg (hp : 1 < p) (γ : E → ℝ) (a : E → E)
    (hγ : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (hex : ∃ V, IsAdmissible γ a G V) : 0 ≤ reducedQuadraticCost γ a G := by
  obtain ⟨V, hV⟩ := hex
  let _ : Nonempty {V : W1p0 (ENNReal.ofReal p) μ Ω // IsAdmissible γ a G V} := ⟨⟨V, hV⟩⟩
  apply le_ciInf
  intro W
  exact quadraticCost_nonneg hp γ a hγ G W.1 W.2

theorem exists_admissible_le_cost_limit [IsFiniteMeasure (μ.restrict Ω)]
    (c C M ℓ : ℝ) (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hΩb : Bornology.IsBounded Ω) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγlo : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ1 : ∀ n, |τ n| ≤ 1) (hτ : Tendsto τ atTop (𝓝 0))
    (V : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hbound : ∀ n, Recovery.competitorCost γ a G (V n) (τ n) ≤ M)
    (hcost : Tendsto (fun n => Recovery.competitorCost γ a G (V n) (τ n)) atTop (𝓝 ℓ)) :
    ∃ W : W1p0 (ENNReal.ofReal p) μ Ω, IsAdmissible γ a G W ∧ quadraticCost γ a G W ≤ ℓ := by
  let b : ℕ → Lp E (ENNReal.ofReal p) (μ.restrict Ω) := fun n => G + DirichletGraph.vectorGradient (V n)
  have hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x := hγlo.mono fun _ hx => lt_of_lt_of_le hc hx
  have hγabs : ∀ᵐ x ∂μ.restrict Ω, |γ x| ≤ C := by
    filter_upwards [hγpos, hγhi] with x hx hxC
    rwa [abs_of_pos hx]
  have hFi (n : ℕ) : Integrable (fun x => secondRemainder p (γ x) (τ n) (a x) (b n x)) (μ.restrict Ω) :=
    secondRemainder_integrable_allp p C (τ n) hp γ a (b n) hγm hγabs ha (Lp.memLp (b n))
  have hΩ : μ Ω ≠ ∞ := by simpa using measure_ne_top (μ.restrict Ω) Set.univ
  obtain ⟨W, U, hU, hzero, hweak⟩ := SingularCompactness.exists_graph_weak_limit_critical_zero c M
    hp hp2 hc hΩ hΩb γ a hγlo ha G τ hτne hτ1 hτ V hFi hbound
  have hcritical : ∀ᵐ x ∂μ.restrict Ω, a x = 0 → (G + DirichletGraph.vectorGradient W) x = 0 := by
    simpa only [Set.mem_setOf_eq] using ae_imp_of_ae_restrict hzero
  have hbnorm := singular_sequence_Lp_norm_bound c M hp hp2 hc γ a hγlo ha τ hτne hτ1 b hFi hbound
  have hquadratic := singular_quadratic_le_cost_limit hU C
    (1 + max 0 ((∫ x, ‖a x‖ ^ p ∂μ.restrict Ω) + singularLpConstant p c * M)) ℓ hp hp2 hC
      γ a hγm ha.aestronglyMeasurable hγpos hγhi τ hτne hτ b
        (G + DirichletGraph.vectorGradient W) hbnorm hweak hcritical hFi (hcost.mono_left hU)
  exact ⟨W, ⟨hcritical, hquadratic.1⟩, hquadratic.2⟩

end WeightedCalderon.SingularRecovery

end
