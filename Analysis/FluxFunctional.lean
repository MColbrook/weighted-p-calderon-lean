module

public import WeightedMeasure
public import EllipticPdes.SobolevP.PLaplacian

/-!
# Actual continuous linear weighted nonlinear-flux pairings

For a fixed actual Lp background gradient, the weighted p-Laplace flux acts
continuously and linearly on every actual Lp test gradient. Its integral formula,
integrability, and an operator-norm bound are proved by the actual weighted
measure and Holder pairing, including 1<p<2 and zero background values.

The unweighted `PLap.pairCLM`, its Holder bound, and integrability are reused
from EllipticPDE, Alejandro Soto Franco, Apache-2.0, immutable commit
`216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`, exact Lean 4.35.0 / Mathlib pin.
No bounded flux functional or numerical estimate is supplied as a hypothesis.
Author of the weighted bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.FluxFunctional

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Freeze the actual background gradient and form its bounded linear weighted
nonlinear-flux pairing on all Lp test gradients. -/
def pairing (γ : α → ℝ) (C : ℝ) (hupper : ∀ᵐ x ∂μ, γ x ≤ C)
    (hp : 1 < p) (G : Lp E (ENNReal.ofReal p) μ) :
    Lp E (ENNReal.ofReal p) μ →L[ℝ] ℝ :=
  (PLap.pairCLM (LinearIsometryEquiv.refl ℝ E) hp
    (WeightedLp.toWeighted μ γ C hupper G)).comp
      (WeightedLp.toWeighted μ γ C hupper)

/-- The continuous linear map is exactly the actual coefficient-flux integral. -/
theorem pairing_apply (γ : α → ℝ) (C : ℝ) (hupper : ∀ᵐ x ∂μ, γ x ≤ C)
    (hp : 1 < p) (hγm : AEStronglyMeasurable γ μ) (hγp : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (G V : Lp E (ENNReal.ofReal p) μ) :
    pairing γ C hupper hp G V =
      ∫ x, γ x * ‖G x‖ ^ (p - 2) * ⟪G x, V x⟫_ℝ ∂μ := by
  rw [pairing, ContinuousLinearMap.comp_apply, PLap.pairCLM_apply]
  calc
    (∫ x, ‖(WeightedLp.toWeighted μ γ C hupper G) x‖ ^ (p - 2) *
        ⟪(LinearIsometryEquiv.refl ℝ E) ((WeightedLp.toWeighted μ γ C hupper G) x),
          (LinearIsometryEquiv.refl ℝ E) ((WeightedLp.toWeighted μ γ C hupper V) x)⟫_ℝ
        ∂WeightedLp.weightMeasure μ γ) =
      ∫ x, ‖G x‖ ^ (p - 2) * ⟪G x, V x⟫_ℝ ∂WeightedLp.weightMeasure μ γ := by
      apply integral_congr_ae
      filter_upwards [WeightedLp.coeFn_toWeighted μ γ C hupper G,
        WeightedLp.coeFn_toWeighted μ γ C hupper V] with x hG hV
      rw [hG, hV]
      rfl
    _ = ∫ x, γ x * (‖G x‖ ^ (p - 2) * ⟪G x, V x⟫_ℝ) ∂μ :=
      WeightedLp.integral_weightMeasure μ γ _ hγm hγp
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ ↦ by ring)

/-- The coefficient integral in the formula is genuinely integrable. -/
theorem pairing_integrable (γ : α → ℝ) (C : ℝ) (hupper : ∀ᵐ x ∂μ, γ x ≤ C)
    (hp : 1 < p) (hγm : AEStronglyMeasurable γ μ) (hγp : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (G V : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ γ x * ‖G x‖ ^ (p - 2) * ⟪G x, V x⟫_ℝ) μ := by
  have hi := PLap.integrable_pairing (LinearIsometryEquiv.refl ℝ E) hp
    (WeightedLp.toWeighted μ γ C hupper G) (WeightedLp.toWeighted μ γ C hupper V)
  have hbase : Integrable (fun x ↦ ‖G x‖ ^ (p - 2) * ⟪G x, V x⟫_ℝ)
      (WeightedLp.weightMeasure μ γ) := by
    apply hi.congr
    filter_upwards [WeightedLp.coeFn_toWeighted μ γ C hupper G,
      WeightedLp.coeFn_toWeighted μ γ C hupper V] with x hG hV
    rw [hG, hV]
    rfl
  have hweighted := (WeightedLp.integrable_weightMeasure_iff μ γ _ hγm hγp).mp hbase
  apply hweighted.congr
  exact Eventually.of_forall (fun _ ↦ by ring)

/-- An actual quantitative operator bound, expressed in the genuine weighted
Lp norm and the proved bounded change-of-measure operator. -/
theorem norm_pairing_le (γ : α → ℝ) (C : ℝ) (hupper : ∀ᵐ x ∂μ, γ x ≤ C)
    (hp : 1 < p) (G : Lp E (ENNReal.ofReal p) μ) :
    ‖pairing γ C hupper hp G‖ ≤
      ‖WeightedLp.toWeighted μ γ C hupper G‖ ^ (p - 1) *
        ‖(WeightedLp.toWeighted μ γ C hupper :
          Lp E (ENNReal.ofReal p) μ →L[ℝ]
            Lp E (ENNReal.ofReal p) (WeightedLp.weightMeasure μ γ))‖ := by
  have hbound :
      ‖PLap.pairCLM (LinearIsometryEquiv.refl ℝ E) hp
        (WeightedLp.toWeighted μ γ C hupper G)‖ ≤
        ‖WeightedLp.toWeighted μ γ C hupper G‖ ^ (p - 1) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg _) _)
    intro V
    rw [Real.norm_eq_abs]
    exact PLap.abs_pairing_le (LinearIsometryEquiv.refl ℝ E) hp _ V
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

end WeightedCalderon.FluxFunctional
