module

public import WeightedDirichletGraph

/-!
# Actual coefficient integrals for the constructed graph minimiser

The weighted Lp minimiser is expressed using the actual Riesz gradients,
coefficient and restricted volume integrals. Integrability is transported
together with each equality. The background G is any actual Lp vector field;
in the Dirichlet application it is the actual weak gradient of an extension.
The graph-to-distribution and geometric trace identifications remain separate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.DirichletGraph

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual Riesz gradient plus the actual background field. -/
def affineGradient (U : W1p0 (ENNReal.ofReal p) μ Ω)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (x : E) : E :=
  PLap.dualE E (W1p0.gradL U x) + G x

def coefficientEnergy (γ : E → ℝ) (U : W1p0 (ENNReal.ofReal p) μ Ω)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) : ℝ :=
  (1 / p) * ∫ x, γ x * ‖affineGradient U G x‖ ^ p ∂μ.restrict Ω

def coefficientFlux (γ : E → ℝ) (U : W1p0 (ENNReal.ofReal p) μ Ω)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (V : W1p0 (ENNReal.ofReal p) μ Ω) (x : E) : ℝ :=
  γ x * ‖affineGradient U G x‖ ^ (p - 2) *
    ⟪affineGradient U G x, PLap.dualE E (W1p0.gradL V x)⟫_ℝ

theorem coeFn_weightedGradient (γ : E → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U =ᵐ[
      WeightedLp.weightMeasure (μ.restrict Ω) γ]
        fun x => PLap.dualE E (W1p0.gradL U x) := by
  have hac : WeightedLp.weightMeasure (μ.restrict Ω) γ ≪ μ.restrict Ω :=
    withDensity_absolutelyContinuous _ _
  exact (WeightedLp.coeFn_toWeighted (μ.restrict Ω) γ C hupper (vectorGradient U)).trans
    (hac.ae_eq (coeFn_vectorGradient U))

theorem coeFn_weighted_affineGradient (γ : E → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (U : W1p0 (ENNReal.ofReal p) μ Ω) (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U +
      WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) =ᵐ[
        WeightedLp.weightMeasure (μ.restrict Ω) γ] affineGradient U G := by
  filter_upwards [Lp.coeFn_add
      (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U)
      (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G),
    coeFn_weightedGradient γ C hupper U,
    WeightedLp.coeFn_toWeighted (μ.restrict Ω) γ C hupper G] with x hadd hgrad hG
  simp only [hadd, Pi.add_apply, hgrad, hG, affineGradient]

theorem coefficientEnergy_eq_affineEnergy (hp : 1 < p) (γ : E → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγp : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (U : W1p0 (ENNReal.ofReal p) μ Ω) (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    coefficientEnergy γ U G =
      AffineLp.affineEnergy (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper)
        (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) U := by
  rw [coefficientEnergy, AffineLp.affineEnergy, ← PLap.integral_norm_rpow_eq hp]
  congr 1
  rw [← WeightedLp.integral_weightMeasure (μ.restrict Ω) γ
    (fun x => ‖affineGradient U G x‖ ^ p) hγm hγp]
  apply integral_congr_ae
  filter_upwards [coeFn_weighted_affineGradient γ C hupper U G] with x hx
  rw [hx]

theorem coefficientEnergy_integrable (hp : 1 < p) (γ : E → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγp : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x)
    (U : W1p0 (ENNReal.ofReal p) μ Ω) (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    Integrable (fun x => γ x * ‖affineGradient U G x‖ ^ p) (μ.restrict Ω) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hmem : MemLp (affineGradient U G) (ENNReal.ofReal p)
      (WeightedLp.weightMeasure (μ.restrict Ω) γ) :=
    (Lp.memLp _).ae_eq (coeFn_weighted_affineGradient γ C hupper U G)
  have hi : Integrable (fun x => ‖affineGradient U G x‖ ^ p)
      (WeightedLp.weightMeasure (μ.restrict Ω) γ) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  exact (WeightedLp.integrable_weightMeasure_iff (μ.restrict Ω) γ
    (fun x => ‖affineGradient U G x‖ ^ p) hγm hγp).mp hi

/-- The exact coefficient-integral weak identity against every actual
zero-trace graph test, including the integrability of each flux pairing. -/
def IsCoefficientStationary (γ : E → ℝ) (U : W1p0 (ENNReal.ofReal p) μ Ω)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) : Prop :=
  ∀ V : W1p0 (ENNReal.ofReal p) μ Ω,
    Integrable (coefficientFlux γ U G V) (μ.restrict Ω) ∧
      (∫ x, coefficientFlux γ U G V x ∂μ.restrict Ω) = 0

/-- Actual existence with finite coefficient energy, global minimality and
the actual coefficient-integral weak identity for every graph test. -/
theorem exists_coefficient_minimizer (hΩ : μ Ω ≠ ∞)
    (hp : 1 < p) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (C c : ℝ) (hc : 0 < c)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hlower : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    ∃ U : W1p0 (ENNReal.ofReal p) μ Ω,
      Integrable (fun x => γ x * ‖affineGradient U G x‖ ^ p) (μ.restrict Ω) ∧
      (∀ V : W1p0 (ENNReal.ofReal p) μ Ω, coefficientEnergy γ U G ≤ coefficientEnergy γ V G) ∧
      IsCoefficientStationary γ U G := by
  have hγp : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x := hlower.mono (fun _ hx => hc.le.trans hx)
  obtain ⟨U, hmin, hstation⟩ := exists_weighted_affine_minimizer
    (μ := μ) (Ω := Ω) hΩ hp hΩb γ C c hc hupper hlower G
  refine ⟨U, coefficientEnergy_integrable hp γ C hupper hγm hγp U G, ?_, ?_⟩
  · intro V
    rw [coefficientEnergy_eq_affineEnergy hp γ C hupper hγm hγp,
      coefficientEnergy_eq_affineEnergy hp γ C hupper hγm hγp]
    exact hmin V
  · intro V
    obtain ⟨hi, hz⟩ := hstation V
    let F : E → ℝ := fun x => ‖affineGradient U G x‖ ^ (p - 2) *
      ⟪affineGradient U G x, PLap.dualE E (W1p0.gradL V x)⟫_ℝ
    have hiF : Integrable F (WeightedLp.weightMeasure (μ.restrict Ω) γ) := by
      apply hi.congr
      filter_upwards [coeFn_weighted_affineGradient γ C hupper U G,
        coeFn_weightedGradient γ C hupper V] with x hbg hvg
      rw [hbg, hvg]
    have hiγF := (WeightedLp.integrable_weightMeasure_iff (μ.restrict Ω) γ F hγm hγp).mp hiF
    have hdensity : coefficientFlux γ U G V = fun x => γ x * F x := by
      funext x
      dsimp [coefficientFlux, F]
      ring
    rw [hdensity]
    refine ⟨hiγF, ?_⟩
    rw [← WeightedLp.integral_weightMeasure (μ.restrict Ω) γ F hγm hγp]
    convert hz using 1
    apply integral_congr_ae
    filter_upwards [coeFn_weighted_affineGradient γ C hupper U G,
      coeFn_weightedGradient γ C hupper V] with x hbg hvg
    rw [hbg, hvg]

end WeightedCalderon.DirichletGraph

end
