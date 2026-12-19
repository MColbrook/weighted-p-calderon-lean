module

public import SuperquadraticIntegrability
public import AffineLpMinimization

/-!
# Actual nonlinear remainder integrability for all p>1

The exact remainder is integrable for arbitrary actual Lp background and
competitor fields and a bounded measurable coefficient. This includes
competitors nonzero on the singular critical set. It follows directly
from genuine energy integrability and the attributed pinned EllipticPDE
Holder estimate for the actual nonlinear flux pairing.
-/

@[expose] public section

namespace WeightedCalderon

open EllipticPdes Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integrable_bounded_coefficient_mul (C : ℝ) (γ f : X → ℝ)
    (hγ : AEStronglyMeasurable γ μ) (hbound : ∀ᵐ x ∂μ, |γ x| ≤ C)
    (hf : Integrable f μ) : Integrable (fun x => γ x * f x) μ := by
  apply (hf.norm.const_mul C).mono' (hγ.mul hf.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem energyDensity_integrable_allp (p C : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a : X → E) (hγ : AEStronglyMeasurable γ μ)
    (hbound : ∀ᵐ x ∂μ, |γ x| ≤ C) (ha : MemLp a (ENNReal.ofReal p) μ) :
    Integrable (fun x => energyDensity p (γ x) (a x)) μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hai : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ha.integrable_norm_rpow (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top
  apply ((integrable_bounded_coefficient_mul C γ _ hγ hbound hai).const_mul (1 / p)).congr
  exact Eventually.of_forall fun x => by
    dsimp [energyDensity]
    ring

theorem fluxInner_integrable_allp (p C : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b : X → E) (hγ : AEStronglyMeasurable γ μ)
    (hbound : ∀ᵐ x ∂μ, |γ x| ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Integrable (fun x => ⟪b x, flux p (γ x) (a x)⟫_ℝ) μ := by
  apply (integrable_bounded_coefficient_mul C γ _ hγ hbound (PLap.integrable_pair hp ha hb)).congr
  exact Eventually.of_forall fun x => by
    simp only [flux, inner_smul_right, real_inner_comm]
    ring

/-- Genuine integrability of the literal exact remainder for every real
parameter and every p>1, including singular critical-set competitors. -/
theorem secondRemainder_integrable_allp (p C t : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b : X → E) (hγ : AEStronglyMeasurable γ μ)
    (hbound : ∀ᵐ x ∂μ, |γ x| ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Integrable (fun x => secondRemainder p (γ x) t (a x) (b x)) μ := by
  have hsum : MemLp (fun x => a x + t • b x) (ENNReal.ofReal p) μ := by
    convert! ha.add (hb.const_smul t) using 1
  have hs := energyDensity_integrable_allp p C hp γ _ hγ hbound hsum
  have ha' := energyDensity_integrable_allp p C hp γ a hγ hbound ha
  have hf := fluxInner_integrable_allp p C hp γ a b hγ hbound ha hb
  apply (((hs.sub ha').sub (hf.const_mul t)).const_mul (2 / t ^ 2)).congr
  exact Eventually.of_forall fun x => by
    simp only [secondRemainder, Pi.sub_apply]

end WeightedCalderon
