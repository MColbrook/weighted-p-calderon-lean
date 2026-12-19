module

public import CriticalRegularizedFlux

/-!
# The actual smooth regularized energy and its genuine Hessian

The density gamma/p*(epsilon+|a|^2)^(p/2) is differentiated, rather
than using a separately assumed variational flux or elliptic tensor.
The resulting Hessian has the epsilon-independent relative p-structure
proved in CriticalRegularizedFlux, including at a=0 and for 1<p<2.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false

def regularizedEnergyDensity (p γ ε : ℝ) (a : E) : ℝ :=
  γ / p * (ε + ‖a‖ ^ 2) ^ (p / 2)

def regularizedEnergyHessian (p γ ε : ℝ) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (regularizedTensor p γ ε a)

set_option maxHeartbeats 1500000 in
theorem hasFDerivAt_regularizedEnergyDensity (p γ ε : ℝ) (hp : p ≠ 0) (hε : 0 < ε) (a : E) :
    HasFDerivAt (regularizedEnergyDensity p γ ε) (innerSL ℝ (regularizedFlux p γ ε a)) a := by
  have hB := (hasStrictFDerivAt_norm_sq a).hasFDerivAt.const_add ε
  have hr := hB.rpow_const (p := p / 2) (Or.inl (regularizedBase_pos ε hε a).ne')
  have hf := hr.const_mul (γ / p)
  convert! hf using 1
  ext v
  simp only [regularizedFlux, innerSL_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul, smul_smul]
  rw [show p / 2 - 1 = (p - 2) / 2 by ring]
  field_simp [hp]
  <;> ring

theorem fderiv_regularizedEnergyDensity (p γ ε : ℝ) (hp : p ≠ 0) (hε : 0 < ε) (a : E) :
    fderiv ℝ (regularizedEnergyDensity p γ ε) a = innerSL ℝ (regularizedFlux p γ ε a) :=
  (hasFDerivAt_regularizedEnergyDensity p γ ε hp hε a).fderiv

set_option maxHeartbeats 1000000 in
theorem regularizedEnergyDensity_contDiff (p γ ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedEnergyDensity p γ ε : E → ℝ) := by
  have hB : ContDiff ℝ ∞ (fun a : E => ε + ‖a‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hpow : ContDiff ℝ ∞ (fun a : E => (ε + ‖a‖ ^ 2) ^ (p / 2)) :=
    hB.rpow_const_of_ne (fun a => (regularizedBase_pos ε hε a).ne')
  exact contDiff_const.mul hpow

set_option maxHeartbeats 1000000 in
theorem hasFDerivAt_fderiv_regularizedEnergyDensity (p γ ε : ℝ)
    (hp : p ≠ 0) (hε : 0 < ε) (a : E) :
    HasFDerivAt (fderiv ℝ (regularizedEnergyDensity p γ ε)) (regularizedEnergyHessian p γ ε a) a := by
  have heq : fderiv ℝ (regularizedEnergyDensity p γ ε) =
      fun x : E => innerSL ℝ (regularizedFlux p γ ε x) :=
    funext (fderiv_regularizedEnergyDensity p γ ε hp hε)
  rw [heq]
  exact (innerSL ℝ).hasFDerivAt.comp a (hasFDerivAt_regularizedFlux p γ ε hε a)

theorem regularizedEnergyHessian_apply (p γ ε : ℝ) (a v w : E) :
    regularizedEnergyHessian p γ ε a v w = ⟪regularizedTensor p γ ε a v, w⟫_ℝ := rfl

theorem regularizedEnergyHessian_positive (p γ ε : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (hε : 0 < ε) (a v : E) (hv : v ≠ 0) :
    0 < regularizedEnergyHessian p γ ε a v v := by
  rw [regularizedEnergyHessian_apply, real_inner_comm]
  exact regularizedTensor_positive p γ ε hp hγ hε a v hv


end WeightedCalderon.CriticalRegularity
