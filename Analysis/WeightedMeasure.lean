module

public import WeakProblemBridge
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual weighted volume and equivalent Lp spaces

The measure below is the genuine density-weighted base measure. Actual upper
and positive lower coefficient bounds prove mutual measure domination. The
bounded linear identity maps between the actual Lp quotient spaces reuse
Mathlib's `LpToLpOfMeasureLeSMul`, including its a.e. representative theorem.
The integral and integrability identities retain the actual coefficient.

The final compactness lemma derives a strictly positive lower bound from the
paper's actual smooth positive weight on a bounded smooth domain. No bound,
weighted integral identity or Sobolev trace theorem is an assumed field.

Author: Codex AI. Mathlib infrastructure retains
its original Apache-2.0 attribution.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeightedLp

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {α F : Type*} [MeasurableSpace α]

/-- Genuine coefficient-weighted measure. In the Sobolev application the
base measure is actual Lebesgue volume restricted to the actual domain. -/
def weightMeasure (μ : Measure α) (γ : α → ℝ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (γ x))

theorem weightMeasure_le (μ : Measure α) (γ : α → ℝ) (C : ℝ)
    (hγ : ∀ᵐ x ∂μ, γ x ≤ C) : weightMeasure μ γ ≤ ENNReal.ofReal C • μ := by
  have h := withDensity_mono (μ := μ) (f := fun x => ENNReal.ofReal (γ x))
    (g := fun _ => ENNReal.ofReal C)
    (hγ.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx))
  simpa only [weightMeasure, withDensity_const] using h

theorem le_weightMeasure (μ : Measure α) (γ : α → ℝ) (c : ℝ)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) : ENNReal.ofReal c • μ ≤ weightMeasure μ γ := by
  have h := withDensity_mono (μ := μ) (f := fun _ => ENNReal.ofReal c)
    (g := fun x => ENNReal.ofReal (γ x))
    (hγ.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx))
  simpa only [weightMeasure, withDensity_const] using h

theorem baseMeasure_le_weightMeasure (μ : Measure α) (γ : α → ℝ)
    (c : ℝ) (hc : 0 < c) (hγ : ∀ᵐ x ∂μ, c ≤ γ x) :
    μ ≤ (ENNReal.ofReal c)⁻¹ • weightMeasure μ γ := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  calc
    μ = (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • μ) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ (ENNReal.ofReal c)⁻¹ • weightMeasure μ γ := by
      apply Measure.le_iff.mpr
      intro s hs
      have hpoint := Measure.le_iff.mp (le_weightMeasure μ γ c hγ) s hs
      simp only [Measure.smul_apply, smul_eq_mul] at hpoint ⊢
      exact mul_le_mul_of_nonneg_left hpoint zero_le

/-- The actual weighted integral equals the actual coefficient integral. -/
theorem integral_weightMeasure (μ : Measure α) (γ f : α → ℝ)
    (hγm : AEStronglyMeasurable γ μ) (hγ : ∀ᵐ x ∂μ, 0 ≤ γ x) :
    (∫ x, f x ∂weightMeasure μ γ) = ∫ x, γ x * f x ∂μ := by
  rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hγm.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hγ] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Integrability is transported together with the integral, so totalised
Bochner notation cannot supply an unproved finiteness claim. -/
theorem integrable_weightMeasure_iff (μ : Measure α) (γ f : α → ℝ)
    (hγm : AEStronglyMeasurable γ μ) (hγ : ∀ᵐ x ∂μ, 0 ≤ γ x) :
    Integrable f (weightMeasure μ γ) ↔ Integrable (fun x => γ x * f x) μ := by
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul₀'
    hγm.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [hγ] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

section LpMaps

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ℝ≥0∞} [Fact (1 ≤ P)]

/-- The actual bounded linear identity from base Lp to weighted Lp. -/
def toWeighted (μ : Measure α) (γ : α → ℝ) (C : ℝ)
    (hγ : ∀ᵐ x ∂μ, γ x ≤ C) : Lp F P μ →L[ℝ] Lp F P (weightMeasure μ γ) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (weightMeasure_le μ γ C hγ)

/-- The actual inverse identity, controlled by the positive lower bound. -/
def fromWeighted (μ : Measure α) (γ : α → ℝ) (c : ℝ) (hc : 0 < c)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) : Lp F P (weightMeasure μ γ) →L[ℝ] Lp F P μ :=
  Lp.LpToLpOfMeasureLeSMul
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
    (baseMeasure_le_weightMeasure μ γ c hc hγ)

theorem coeFn_toWeighted (μ : Measure α) (γ : α → ℝ) (C : ℝ)
    (hγ : ∀ᵐ x ∂μ, γ x ≤ C) (G : Lp F P μ) :
    toWeighted μ γ C hγ G =ᵐ[weightMeasure μ γ] G :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (weightMeasure_le μ γ C hγ) G

theorem coeFn_fromWeighted (μ : Measure α) (γ : α → ℝ) (c : ℝ) (hc : 0 < c)
    (hγ : ∀ᵐ x ∂μ, c ≤ γ x) (G : Lp F P (weightMeasure μ γ)) :
    fromWeighted μ γ c hc hγ G =ᵐ[μ] G :=
  Lp.coeFn_LpToLpOfMeasureLeSMul
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')
    (baseMeasure_le_weightMeasure μ γ c hc hγ) G

/-- Both maps are the actual identity on a.e. classes, rather than an
arbitrarily selected equivalence of abstract spaces. -/
theorem fromWeighted_toWeighted (μ : Measure α) (γ : α → ℝ) (C c : ℝ)
    (hc : 0 < c) (hupper : ∀ᵐ x ∂μ, γ x ≤ C) (hlower : ∀ᵐ x ∂μ, c ≤ γ x)
    (G : Lp F P μ) :
    fromWeighted μ γ c hc hlower (toWeighted μ γ C hupper G) = G := by
  have hac : μ ≪ weightMeasure μ γ := Measure.absolutelyContinuous_of_le_smul
    (baseMeasure_le_weightMeasure μ γ c hc hlower)
  apply Lp.ext
  exact (coeFn_fromWeighted μ γ c hc hlower _).trans
    (hac.ae_eq (coeFn_toWeighted μ γ C hupper G))

theorem toWeighted_fromWeighted (μ : Measure α) (γ : α → ℝ) (C c : ℝ)
    (hc : 0 < c) (hupper : ∀ᵐ x ∂μ, γ x ≤ C) (hlower : ∀ᵐ x ∂μ, c ≤ γ x)
    (G : Lp F P (weightMeasure μ γ)) :
    toWeighted μ γ C hupper (fromWeighted μ γ c hc hlower G) = G := by
  have hac : weightMeasure μ γ ≪ μ := withDensity_absolutelyContinuous μ _
  apply Lp.ext
  exact (coeFn_toWeighted μ γ C hupper _).trans
    (hac.ae_eq (coeFn_fromWeighted μ γ c hc hlower G))

end LpMaps

end WeightedCalderon.WeightedLp

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter

/-- Actual compactness and positivity on the whole closure give a strictly
positive uniform lower bound for the actual coefficient. -/
theorem SmoothPositiveWeight.lower_bound_on_closure {n : ℕ}
    (D : SmoothBoundedDomain n) {γ : Space n → ℝ}
    (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure (D.carrier : Set (Space n)), c ≤ γ x := by
  obtain ⟨O, hO, hγsmooth⟩ := hγ.1
  have hK : IsCompact (closure (D.carrier : Set (Space n))) := D.bounded.isCompact_closure
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn (D.nonempty.mono subset_closure)
    (hγsmooth.continuousOn.mono hO)
  exact ⟨γ x, hγ.2 x hx, fun y hy => hmin hy⟩

end WeightedCalderon.WeakProblem

end
