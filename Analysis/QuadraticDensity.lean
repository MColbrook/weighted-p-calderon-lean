module

public import SingularReducedQuadratic
public import WeightedGradientSpace

/-! The finite literal quadratic-energy domain is closed under actual sums
and scalar multiplication. This follows from the actual square-root tensor
and genuine L2 membership; no boundedness of the singular coefficient is
assumed. The midpoint identity is the actual pointwise quadratic algebra. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tensorSqrt_memLp_two_of_quadratic (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hQ : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ) :
    MemLp (fun x => tensorSqrt p (γ x) (a x) (b x)) 2 μ := by
  have hSm := tensorSqrt_aestronglyMeasurable p γ a b hγm ham hbm
  apply (memLp_two_iff_integrable_sq_norm hSm).mpr
  apply hQ.congr
  filter_upwards [hγnonneg] with x hx
  exact (tensorSqrt_norm_sq p (γ x) hp hx (a x) (b x)).symm

theorem quadratic_integrable_add (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b c : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hcm : AEStronglyMeasurable c μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hQb : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ)
    (hQc : Integrable (fun x => ⟪c x, fluxDerivative p (γ x) (a x) (c x)⟫_ℝ) μ) :
    Integrable (fun x => ⟪b x + c x, fluxDerivative p (γ x) (a x) (b x + c x)⟫_ℝ) μ := by
  have hSb := tensorSqrt_memLp_two_of_quadratic p hp γ a b hγm ham hbm hγnonneg hQb
  have hSc := tensorSqrt_memLp_two_of_quadratic p hp γ a c hγm ham hcm hγnonneg hQc
  have hi := (memLp_two_iff_integrable_sq_norm (hSb.aestronglyMeasurable.add hSc.aestronglyMeasurable)).mp (hSb.add hSc)
  apply hi.congr
  filter_upwards [hγnonneg] with x hx
  simp only [Pi.add_apply, ← map_add]
  exact tensorSqrt_norm_sq p (γ x) hp hx (a x) (b x + c x)

theorem quadratic_integrable_smul (p s : ℝ) (γ : X → ℝ) (a b : X → E)
    (hQb : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ) :
    Integrable (fun x => ⟪s • b x, fluxDerivative p (γ x) (a x) (s • b x)⟫_ℝ) μ := by
  apply (hQb.const_mul (s ^ 2)).congr
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [map_smul, real_inner_smul_left, inner_smul_right]
    ring

theorem quadratic_integrable_sub (p : ℝ) (hp : 1 < p)
    (γ : X → ℝ) (a b c : X → E)
    (hγm : AEStronglyMeasurable γ μ) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (hcm : AEStronglyMeasurable c μ)
    (hγnonneg : ∀ᵐ x ∂μ, 0 ≤ γ x)
    (hQb : Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (b x)⟫_ℝ) μ)
    (hQc : Integrable (fun x => ⟪c x, fluxDerivative p (γ x) (a x) (c x)⟫_ℝ) μ) :
    Integrable (fun x => ⟪b x - c x, fluxDerivative p (γ x) (a x) (b x - c x)⟫_ℝ) μ := by
  have hneg : Integrable (fun x => ⟪-c x, fluxDerivative p (γ x) (a x) (-c x)⟫_ℝ) μ := by
    simpa only [neg_one_smul] using quadratic_integrable_smul p (-1) γ a c hQc
  simpa only [sub_eq_add_neg] using
    quadratic_integrable_add p hp γ a b (fun x => -c x) hγm ham hbm hcm.neg hγnonneg hQb hneg

theorem quadratic_midpoint_identity (p γ : ℝ) (a b c : E) :
    ⟪(1 / 2 : ℝ) • (b + c), fluxDerivative p γ a ((1 / 2 : ℝ) • (b + c))⟫_ℝ =
      (⟪b, fluxDerivative p γ a b⟫_ℝ + ⟪c, fluxDerivative p γ a c⟫_ℝ) / 2 -
        ⟪b - c, fluxDerivative p γ a (b - c)⟫_ℝ / 4 := by
  simp only [map_smul, map_add, map_sub, real_inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

end WeightedCalderon

end
