module

public import TensorProof
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Actual derivatives of the weighted nonlinear flux and energy density

For fixed spatial weight `γ`, this module differentiates the map
`a ↦ γ * ‖a‖^(p-2) • a` with respect to the gradient vector `a`. At every
nonzero vector, its Fréchet derivative is the tensor in manuscript equation
`eq:linearized-tensor`. This is a derivative theorem, not an assumed formula.

The nonzero norm-power derivative adapts the nonzero branch of Mathlib's
`hasFDerivAt_norm_rpow` (Floris van Doorn and Heather Macbeth, Apache-2.0).
The global energy-density derivative directly reuses that existing proof.
Mathlib's product, composition, smoothness and real-power theorems are also
reused. The pointwise algebraic bounds are from the attributed TensorProof
module. These results do not assert differentiability of a PDE solution map
or of a reduced boundary energy.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The manuscript tensor as a continuous linear map. The scalar is the
weight at a fixed spatial point; differentiation is in the vector argument. -/
noncomputable def fluxDerivative (p γ : ℝ) (a : E) : E →L[ℝ] E :=
  (γ * ‖a‖ ^ (p - 2)) • ContinuousLinearMap.id ℝ E +
    ((γ * ‖a‖ ^ (p - 2) * (p - 2) / ‖a‖ ^ 2) • innerSL ℝ a).smulRight a

/-- Evaluation identifies the continuous tensor map with the exact displayed
pointwise action; the identity also holds at zero under real-power conventions. -/
theorem fluxDerivative_apply (p γ : ℝ) (a v : E) :
    fluxDerivative p γ a v = linearizedAction p γ a v := by
  simp only [fluxDerivative, linearizedAction, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  rw [smul_add, smul_smul]
  congr 1
  congr 1
  ring

/-- At a nonzero vector, every real power of the norm has the expected
Fréchet derivative. No restriction on the real exponent is needed here.
Adapted from the nonzero branch of Mathlib's `hasFDerivAt_norm_rpow`. -/
theorem hasFDerivAt_norm_rpow_of_ne (q : ℝ) (a : E) (ha : a ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖ ^ q)
      ((q * ‖a‖ ^ (q - 2)) • innerSL ℝ a) a := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq a).rpow_const (p := q / 2) (by simp [ha]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- The nonlinear flux is actually Fréchet differentiable at every nonzero
gradient, with precisely the tensor used in the paper. All real `p` and `γ`
are permitted; in particular this preserves every `1 < p < ∞`. -/
theorem hasFDerivAt_flux (p γ : ℝ) (a : E) (ha : a ≠ 0) :
    HasFDerivAt (flux p γ) (fluxDerivative p γ a) a := by
  have hr := hasFDerivAt_norm_rpow_of_ne (p - 2) a ha
  have hc := hr.const_mul γ
  have hf := hc.smul (hasFDerivAt_id a)
  have hpow : ‖a‖ ^ (p - 2 - 2) = ‖a‖ ^ (p - 2) / ‖a‖ ^ (2 : ℕ) := by
    simpa only [Real.rpow_ofNat] using
      (Real.rpow_sub (norm_pos_iff.mpr ha) (p - 2) 2)
  convert hf using 1
  · rfl
  · ext v
    simp only [fluxDerivative, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hpow]
    congr 1
    congr 1
    ring

/-- The total derivative operator equals the manuscript tensor. -/
theorem fderiv_flux (p γ : ℝ) (a : E) (ha : a ≠ 0) :
    fderiv ℝ (flux p γ) a = fluxDerivative p γ a :=
  (hasFDerivAt_flux p γ a ha).fderiv

/-- Smoothness of the flux at each nonzero gradient, for every smoothness order. -/
theorem contDiffAt_flux (p γ : ℝ) (a : E) (ha : a ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (flux p γ) a := by
  have hr : ContDiffAt ℝ n (fun x : E => ‖x‖ ^ (p - 2)) a :=
    (contDiffAt_norm ℝ ha).rpow_const_of_ne (norm_ne_zero_iff.mpr ha)
  exact (contDiffAt_const.mul hr).smul contDiffAt_id

/-- Smoothness on the entire noncritical set, without a finite-dimensional
or exponent restriction. -/
theorem contDiffOn_flux (p γ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (flux p γ) {a : E | a ≠ 0} := by
  intro a ha
  exact (contDiffAt_flux p γ a ha).contDiffWithinAt

/-- Positivity of the actual flux derivative in the full exponent range. -/
theorem fluxDerivative_positive (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) (hv : v ≠ 0) :
    0 < ⟪v, fluxDerivative p γ a v⟫_ℝ := by
  rw [fluxDerivative_apply]
  exact linearizedAction_positive p γ hp hγ a v ha hv

/-- Symmetry of the actual Fréchet derivative, rather than only a displayed
algebraic tensor whose connection to differentiation has been assumed. -/
theorem fluxDerivative_symmetric (p γ : ℝ) (a v w : E) :
    ⟪v, fluxDerivative p γ a w⟫_ℝ = ⟪w, fluxDerivative p γ a v⟫_ℝ := by
  simp only [fluxDerivative_apply]
  exact linearizedAction_symmetric p γ a v w

/-- The exact ellipticity constants of the actual derivative. -/
theorem fluxDerivative_bounds (p γ : ℝ) (hγ : 0 ≤ γ) (a v : E) (ha : a ≠ 0) :
    (γ * ‖a‖ ^ (p - 2)) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      ⟪v, fluxDerivative p γ a v⟫_ℝ ∧
    ⟪v, fluxDerivative p γ a v⟫_ℝ ≤
      (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  simp only [fluxDerivative_apply]
  exact linearizedAction_bounds p γ hγ a v ha

/-- The pointwise energy integrand in `Φγ(v) = (1/p) ∫ γ ‖∇v‖^p`.
The spatial weight is fixed while the gradient vector is differentiated. -/
noncomputable def energyDensity (p γ : ℝ) (a : E) : ℝ :=
  γ / p * ‖a‖ ^ p

/-- The energy density has the nonlinear flux as its first derivative at
every vector, including critical vectors `a = 0`, for every real `p > 1`.
This directly reuses Mathlib's global `hasFDerivAt_norm_rpow` theorem. -/
theorem hasFDerivAt_energyDensity (p γ : ℝ) (hp : 1 < p) (a : E) :
    HasFDerivAt (energyDensity p γ) (innerSL ℝ (flux p γ a)) a := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hd := (hasFDerivAt_norm_rpow a hp).const_mul (γ / p)
  convert hd using 1
  · rfl
  · ext v
    simp only [flux, innerSL_apply_apply, real_inner_smul_left,
      smul_apply, smul_eq_mul]
    field_simp [hp0]

/-- Identification of the total energy-density derivative on the whole space. -/
theorem fderiv_energyDensity (p γ : ℝ) (hp : 1 < p) (a : E) :
    fderiv ℝ (energyDensity p γ) a = innerSL ℝ (flux p γ a) :=
  (hasFDerivAt_energyDensity p γ hp a).fderiv

/-- The first energy variation exists and is continuous also at critical vectors. -/
theorem contDiff_energyDensity_one (p γ : ℝ) (hp : 1 < p) :
    ContDiff ℝ 1 (energyDensity p γ : E → ℝ) := by
  exact contDiff_const.mul (contDiff_norm_rpow hp)

/-- The scalar energy density is smooth at every nonzero vector. -/
theorem contDiffAt_energyDensity (p γ : ℝ) (a : E) (ha : a ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (energyDensity p γ) a := by
  have hr : ContDiffAt ℝ n (fun x : E => ‖x‖ ^ p) a :=
    (contDiffAt_norm ℝ ha).rpow_const_of_ne (norm_ne_zero_iff.mpr ha)
  exact contDiffAt_const.mul hr

/-- The noncritical energy Hessian as a continuous bilinear form. -/
noncomputable def energyHessian (p γ : ℝ) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (fluxDerivative p γ a)

/-- The bilinear action of the energy Hessian is precisely the displayed tensor. -/
theorem energyHessian_apply (p γ : ℝ) (a v w : E) :
    energyHessian p γ a v w = ⟪linearizedAction p γ a v, w⟫_ℝ := by
  change ⟪fluxDerivative p γ a v, w⟫_ℝ = _
  rw [fluxDerivative_apply]

/-- Actual differentiability of the first energy derivative, identifying the
Hessian at every noncritical vector. No PDE energy minimization is assumed. -/
theorem hasFDerivAt_fderiv_energyDensity (p γ : ℝ) (hp : 1 < p)
    (a : E) (ha : a ≠ 0) :
    HasFDerivAt (fderiv ℝ (energyDensity p γ)) (energyHessian p γ a) a := by
  have hgradient : fderiv ℝ (energyDensity p γ) =
      fun x : E => innerSL ℝ (flux p γ x) :=
    funext (fderiv_energyDensity p γ hp)
  rw [hgradient]
  exact (innerSL ℝ).hasFDerivAt.comp a (hasFDerivAt_flux p γ a ha)

/-- Identification of the iterated total derivative at a noncritical vector. -/
theorem fderiv_fderiv_energyDensity (p γ : ℝ) (hp : 1 < p)
    (a : E) (ha : a ≠ 0) :
    fderiv ℝ (fderiv ℝ (energyDensity p γ)) a = energyHessian p γ a :=
  (hasFDerivAt_fderiv_energyDensity p γ hp a ha).fderiv

/-- Symmetry of the Hessian bilinear form. -/
theorem energyHessian_symmetric (p γ : ℝ) (a v w : E) :
    energyHessian p γ a v w = energyHessian p γ a w v := by
  calc
    energyHessian p γ a v w = ⟪w, linearizedAction p γ a v⟫_ℝ := by
      rw [energyHessian_apply]
      exact real_inner_comm _ _
    _ = ⟪v, linearizedAction p γ a w⟫_ℝ := linearizedAction_symmetric p γ a w v
    _ = energyHessian p γ a w v := by
      rw [energyHessian_apply]
      exact real_inner_comm _ _

/-- The quadratic bounds of the genuine pointwise second energy variation. -/
theorem energyHessian_bounds (p γ : ℝ) (hγ : 0 ≤ γ) (a v : E) (ha : a ≠ 0) :
    (γ * ‖a‖ ^ (p - 2)) * min 1 (p - 1) * ‖v‖ ^ 2 ≤
      energyHessian p γ a v v ∧
    energyHessian p γ a v v ≤
      (γ * ‖a‖ ^ (p - 2)) * max 1 (p - 1) * ‖v‖ ^ 2 := by
  simpa only [energyHessian_apply,
    real_inner_comm (linearizedAction p γ a v) v] using
    linearizedAction_bounds p γ hγ a v ha

/-- Positive definiteness of the Hessian in both singular and degenerate ranges. -/
theorem energyHessian_positive (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a v : E) (ha : a ≠ 0) (hv : v ≠ 0) :
    0 < energyHessian p γ a v v := by
  rw [energyHessian_apply, real_inner_comm]
  exact linearizedAction_positive p γ hp hγ a v ha hv

end WeightedCalderon
