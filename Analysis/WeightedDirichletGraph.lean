module

public import PoincareGraph
public import AffineLpMinimization
public import WeightedMeasure

/-!
# Actual weighted affine Dirichlet existence on the closed Sobolev graph

The domain space is the actual upstream W1p0 closure of genuine (φ,Dφ) test
graphs. The vector gradient is the actual Riesz dual of its derivative part.
The coefficient changes the actual volume measure using `WeightedMeasure`;
the comparison maps are the actual identity on a.e. Lp classes. Quantitative
Poincare and the positive lower coefficient bound prove a lower norm bound
for this actual weighted gradient map. The proved affine Lp direct method
therefore constructs a genuine minimiser and stationary weighted flux.

No solution, coercivity or minimisation conclusion is assumed. The remaining
bridge from this graph to the `WeakProblem` distributional representative and
the geometric fractional boundary trace is explicitly separate.

Author: Codex AI. The actual Sobolev graph,
reflexivity and Riesz maps reuse Alejandro Soto Franco's EllipticPDE,
commit216a5e79..., Apache-2.0; Lp measure maps reuse Mathlib, Apache-2.0.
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

/-- The quantitative all-p Poincare estimate also gives an actual linear
norm bound, with a strictly positive finite constant. -/
theorem exists_norm_poincare (hp : 1 < p) (hΩb : Bornology.IsBounded Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : W1p0 (ENNReal.ofReal p) μ Ω,
      ‖U‖ ≤ K * ‖W1p0.gradL U‖ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨C, hC, hP⟩ := Poincare.poincare_W1p0_of_bounded (μ := μ) hp hΩb
  let K : ℝ := (C + 1) ^ (1 / p)
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hKp : K ^ p = C + 1 := by
    dsimp [K]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine ⟨K, hK, ?_⟩
  intro U
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _)) hp0).mp
  rw [Real.mul_rpow hK.le (norm_nonneg _), hKp, W1p0.norm_rpow_eq hp]
  nlinarith [hP U]

/-- The actual Riesz vector gradient, as a bounded linear map on the actual
zero-trace Sobolev graph. -/
def vectorGradient : W1p0 (ENNReal.ofReal p) μ Ω →L[ℝ]
    Lp E (ENNReal.ofReal p) (μ.restrict Ω) :=
  ((PLap.dualE E).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    (ENNReal.ofReal p) (μ.restrict Ω)).comp W1p0.gradL

theorem coeFn_vectorGradient (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    vectorGradient U =ᵐ[μ.restrict Ω] fun x => PLap.dualE E (W1p0.gradL U x) :=
  ContinuousLinearMap.coeFn_compLpL
    (PLap.dualE E).toContinuousLinearEquiv.toContinuousLinearMap (W1p0.gradL U)

theorem norm_vectorGradient (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    ‖vectorGradient U‖ = ‖W1p0.gradL U‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
  filter_upwards [coeFn_vectorGradient U] with x hx
  rw [hx, (PLap.dualE E).norm_map]

/-- The actual gradient, viewed in the actual coefficient-weighted Lp space. -/
def weightedGradient (γ : E → ℝ) (C : ℝ)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C) :
    W1p0 (ENNReal.ofReal p) μ Ω →L[ℝ]
      Lp E (ENNReal.ofReal p) (WeightedLp.weightMeasure (μ.restrict Ω) γ) :=
  (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper).comp vectorGradient

/-- Quantitative Poincare and actual inverse Lp comparison give a genuine
lower norm bound for the actual weighted gradient, retaining every p>1. -/
theorem weightedGradient_lower_bound (hp : 1 < p) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (C c : ℝ) (hc : 0 < c)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hlower : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : W1p0 (ENNReal.ofReal p) μ Ω,
      ‖U‖ ≤ K * ‖weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U‖ := by
  obtain ⟨K₀, hK₀, hP⟩ := exists_norm_poincare (μ := μ) hp hΩb
  let B : Lp E (ENNReal.ofReal p) (WeightedLp.weightMeasure (μ.restrict Ω) γ) →L[ℝ]
      Lp E (ENNReal.ofReal p) (μ.restrict Ω) :=
    WeightedLp.fromWeighted (μ.restrict Ω) γ c hc hlower
  refine ⟨K₀ * (‖B‖ + 1), mul_pos hK₀ (by positivity), ?_⟩
  intro U
  have hleft : B (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U) = vectorGradient U :=
    WeightedLp.fromWeighted_toWeighted (μ.restrict Ω) γ C c hc hupper hlower (vectorGradient U)
  calc
    ‖U‖ ≤ K₀ * ‖W1p0.gradL U‖ := hP U
    _ = K₀ * ‖B (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U)‖ := by rw [hleft, norm_vectorGradient]
    _ ≤ K₀ * (‖B‖ * ‖weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) hK₀.le
    _ ≤ (K₀ * (‖B‖ + 1)) * ‖weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U‖ := by
      nlinarith [norm_nonneg (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U)]

/-- A genuine global minimiser and stationary weighted flux for arbitrary
actual background gradient G. The zero-trace space and gradient map are
concrete; the conclusion is not a premise of this construction. -/
theorem exists_weighted_affine_minimizer (hΩ : μ Ω ≠ ∞)
    (hp : 1 < p) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (C c : ℝ) (hc : 0 < c)
    (hupper : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hlower : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x)
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    ∃ U : W1p0 (ENNReal.ofReal p) μ Ω,
      (∀ V : W1p0 (ENNReal.ofReal p) μ Ω,
        AffineLp.affineEnergy (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper)
            (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) U ≤
          AffineLp.affineEnergy (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper)
            (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) V) ∧
      ∀ V : W1p0 (ENNReal.ofReal p) μ Ω,
        Integrable (fun x =>
          ‖(weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U + WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) x‖ ^
            (p - 2) *
          ⟪(weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U + WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) x,
            weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper V x⟫_ℝ)
          (WeightedLp.weightMeasure (μ.restrict Ω) γ) ∧
        (∫ x,
          ‖(weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U + WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) x‖ ^
            (p - 2) *
          ⟪(weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper U + WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) x,
            weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper V x⟫_ℝ
          ∂WeightedLp.weightMeasure (μ.restrict Ω) γ) = 0 := by
  have hX := isReflexive_W1p0 (p := ENNReal.ofReal p) (μ := μ) (Ω := Ω) hΩ
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  obtain ⟨K, hK, hA⟩ := weightedGradient_lower_bound (μ := μ) (Ω := Ω) hp hΩb γ C c hc hupper hlower
  exact AffineLp.exists_minimizer_and_stationary hp hX (weightedGradient (p := p) (μ := μ) (Ω := Ω) γ C hupper)
    (WeightedLp.toWeighted (μ.restrict Ω) γ C hupper G) K hK hA

end WeightedCalderon.DirichletGraph

end
