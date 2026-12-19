module

public import FluxDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit actual square root of the linearised power-law tensor

The manuscript uses `A^(1/2)` in its weighted gradient completion. Here
that operator is constructed explicitly on the radial line and its
orthogonal complement. At every nonzero reference vector the square is
the actual Frechet derivative. At zero the algebra concerns the specified
totalised tensor extension; differentiability there is not asserted for
`1<p<2`. No square-root or spectral conclusion is an assumed field.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

def tensorSqrtAction (p γ : ℝ) (a v : E) : E :=
  Real.sqrt (γ * ‖a‖ ^ (p - 2)) •
    (v + (((Real.sqrt (p - 1) - 1) * ⟪a, v⟫_ℝ) / ‖a‖ ^ 2) • a)

def tensorSqrt (p γ : ℝ) (a : E) : E →L[ℝ] E :=
  Real.sqrt (γ * ‖a‖ ^ (p - 2)) •
    (ContinuousLinearMap.id ℝ E +
      (((Real.sqrt (p - 1) - 1) / ‖a‖ ^ 2) • innerSL ℝ a).smulRight a)

theorem tensorSqrt_apply (p γ : ℝ) (a v : E) :
    tensorSqrt p γ a v = tensorSqrtAction p γ a v := by
  simp only [tensorSqrt, tensorSqrtAction, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  have hcoeff : ((Real.sqrt (p - 1) - 1) / ‖a‖ ^ 2) * ⟪a, v⟫_ℝ =
      ((Real.sqrt (p - 1) - 1) * ⟪a, v⟫_ℝ) / ‖a‖ ^ 2 := by ring
  rw [hcoeff]

theorem rank_one_inner_identity (c : ℝ) (a v w : E) :
    ⟪v + (c * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a,
      w + (c * ⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ =
      ⟪v, w⟫_ℝ + (2 * c + c ^ 2) * ⟪a, v⟫_ℝ * ⟪a, w⟫_ℝ / ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hr0 := norm_ne_zero_iff.mpr ha
  have hvcomm : ⟪v, a⟫_ℝ = ⟪a, v⟫_ℝ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hvcomm]
  field_simp [hr0]
  ring

/-- The square-root inner product is precisely the genuine tensor form,
including the totalised critical-vector cases. -/
theorem tensorSqrt_inner (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (a v w : E) :
    ⟪tensorSqrt p γ a v, tensorSqrt p γ a w⟫_ℝ =
      ⟪v, fluxDerivative p γ a w⟫_ℝ := by
  let weightScale : ℝ := γ * ‖a‖ ^ (p - 2)
  let c : ℝ := Real.sqrt (p - 1) - 1
  have hweightScale : 0 ≤ weightScale := mul_nonneg hγ (Real.rpow_nonneg (norm_nonneg _) _)
  have hweightScalesqrt : Real.sqrt weightScale * Real.sqrt weightScale = weightScale := by
    nlinarith [Real.sq_sqrt hweightScale]
  have hc : 2 * c + c ^ 2 = p - 2 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (sub_pos.mpr hp).le]
  rw [tensorSqrt_apply, tensorSqrt_apply, fluxDerivative_apply]
  change ⟪Real.sqrt weightScale • (v + (c * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a),
      Real.sqrt weightScale • (w + (c * ⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a)⟫_ℝ =
      ⟪v, weightScale • (w + ((p - 2) * ⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a)⟫_ℝ
  rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, hweightScalesqrt,
    rank_one_inner_identity, hc, inner_smul_right, inner_add_right, inner_smul_right]
  have hvcomm : ⟪v, a⟫_ℝ = ⟪a, v⟫_ℝ := real_inner_comm _ _
  rw [hvcomm]
  ring

theorem tensorSqrt_norm_sq (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (a v : E) :
    ‖tensorSqrt p γ a v‖ ^ 2 = ⟪v, fluxDerivative p γ a v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  exact tensorSqrt_inner p γ hp hγ a v v

theorem tensorSqrt_symmetric (p γ : ℝ) (a v w : E) :
    ⟪v, tensorSqrt p γ a w⟫_ℝ = ⟪tensorSqrt p γ a v, w⟫_ℝ := by
  rw [tensorSqrt_apply, tensorSqrt_apply]
  simp only [tensorSqrtAction, inner_smul_right, real_inner_smul_left,
    inner_add_right, inner_add_left]
  have hvcomm : ⟪v, a⟫_ℝ = ⟪a, v⟫_ℝ := real_inner_comm _ _
  rw [hvcomm]
  ring

/-- The constructed operator squares to the specified tensor extension;
at a nonzero reference this is the actual Frechet derivative. -/
theorem tensorSqrt_square (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ) (a v : E) :
    tensorSqrt p γ a (tensorSqrt p γ a v) = fluxDerivative p γ a v := by
  apply ext_inner_left ℝ
  intro w
  rw [tensorSqrt_symmetric]
  exact tensorSqrt_inner p γ hp hγ a w v

theorem tensorSqrt_injective_regular (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a : E) (ha : a ≠ 0) : Function.Injective (tensorSqrt p γ a) := by
  intro v w hvw
  by_contra hne
  have hd : tensorSqrt p γ a (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have hpos := fluxDerivative_positive p γ hp hγ a (v - w) ha (sub_ne_zero.mpr hne)
  have hzero : ⟪v - w, fluxDerivative p γ a (v - w)⟫_ℝ = 0 := by
    rw [← tensorSqrt_norm_sq p γ hp hγ.le, hd]
    simp
  linarith

theorem hasFDerivAt_flux_tensorSqrt_square (p γ : ℝ) (hp : 1 < p) (hγ : 0 ≤ γ)
    (a : E) (ha : a ≠ 0) :
    HasFDerivAt (flux p γ) ((tensorSqrt p γ a).comp (tensorSqrt p γ a)) a := by
  convert! hasFDerivAt_flux p γ a ha using 1
  ext v
  exact tensorSqrt_square p γ hp hγ a v

end

end WeightedCalderon
