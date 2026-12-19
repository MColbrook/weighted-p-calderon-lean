module

public import EuclideanWaveFlux
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Actual real transformed nonlinear flux and its vector derivative

Source (6.2), (6.7): the displayed quadratic-power flux equals the
pushforward of the genuine p-flux. Its Frechet derivative is obtained
from the actual chain rule. Symmetry and positivity are proved for this
actual derivative. No derivative formula is supplied as a theorem field.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def transformedMetric (J : E →L[ℝ] E) : E →L[ℝ] E := J.comp J.adjoint

def transformedQuadratic (J : E →L[ℝ] E) (Z : E) : ℝ := ⟪Z, transformedMetric J Z⟫_ℝ

def transformedFlux (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E) : E :=
  (γ / j) • J (flux p 1 (J.adjoint Z))

def transformedFluxDerivative (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E) : E →L[ℝ] E :=
  (γ / j) • J.comp ((fluxDerivative p 1 (J.adjoint Z)).comp J.adjoint)

theorem transformedQuadratic_eq_norm_sq (J : E →L[ℝ] E) (Z : E) :
    transformedQuadratic J Z = ‖J.adjoint Z‖ ^ 2 := by
  unfold transformedQuadratic transformedMetric
  rw [ContinuousLinearMap.comp_apply, ← J.adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem norm_rpow_eq_sq_rpow (a : E) (r : ℝ) :
    ‖a‖ ^ r = (‖a‖ ^ 2) ^ (r / 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg a)]
  congr 1
  ring

theorem transformedFlux_eq_quadratic (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E) :
    transformedFlux p γ j J Z =
      (γ / j * (transformedQuadratic J Z) ^ ((p - 2) / 2)) • transformedMetric J Z := by
  unfold transformedFlux flux transformedMetric
  rw [one_mul, map_smul, smul_smul, transformedQuadratic_eq_norm_sq,
    ← norm_rpow_eq_sq_rpow]
  rfl

theorem transformedFlux_hasFDerivAt (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E)
    (hZ : J.adjoint Z ≠ 0) :
    HasFDerivAt (transformedFlux p γ j J) (transformedFluxDerivative p γ j J Z) Z := by
  have hd := ((J.hasFDerivAt.comp (J.adjoint Z) (hasFDerivAt_flux p 1 (J.adjoint Z) hZ)).comp Z
    J.adjoint.hasFDerivAt).const_smul (γ / j)
  convert! hd using 1

theorem transformedFlux_fderiv (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E)
    (hZ : J.adjoint Z ≠ 0) :
    fderiv ℝ (transformedFlux p γ j J) Z = transformedFluxDerivative p γ j J Z :=
  (transformedFlux_hasFDerivAt p γ j J Z hZ).fderiv

theorem transformedFlux_contDiffAt (p γ j : ℝ) (J : E →L[ℝ] E) (Z : E)
    (hZ : J.adjoint Z ≠ 0) : ContDiffAt ℝ ∞ (transformedFlux p γ j J) Z := by
  have hinner : ContDiffAt ℝ ∞ (fun z => flux p 1 (J.adjoint z)) Z := by
    convert! (contDiffAt_flux p 1 (J.adjoint Z) hZ).comp Z J.adjoint.contDiff.contDiffAt using 1
  have houter : ContDiffAt ℝ ∞ J (flux p 1 (J.adjoint Z)) := J.contDiff.contDiffAt
  convert! (houter.comp Z hinner).const_smul (γ / j) using 1

theorem transformedFluxDerivative_symmetric (p γ j : ℝ) (J : E →L[ℝ] E) (Z v w : E) :
    ⟪v, transformedFluxDerivative p γ j J Z w⟫_ℝ =
      ⟪w, transformedFluxDerivative p γ j J Z v⟫_ℝ := by
  simp only [transformedFluxDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right]
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_left]
  exact congrArg (fun r : ℝ => γ / j * r)
    (fluxDerivative_symmetric p 1 (J.adjoint Z) (J.adjoint v) (J.adjoint w))

theorem transformedFluxDerivative_positive (p γ j : ℝ) (hp : 1 < p) (hγ : 0 < γ) (hj : 0 < j)
    (J : E →L[ℝ] E) (hJ : Function.Injective J.adjoint) (Z v : E)
    (hZ : J.adjoint Z ≠ 0) (hv : v ≠ 0) :
    0 < ⟪v, transformedFluxDerivative p γ j J Z v⟫_ℝ := by
  have hJv : J.adjoint v ≠ 0 := by
    intro hz
    exact hv (hJ (by simpa only [map_zero] using hz))
  simp only [transformedFluxDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right]
  rw [← J.adjoint_inner_left]
  exact mul_pos (div_pos hγ hj)
    (fluxDerivative_positive p 1 hp zero_lt_one (J.adjoint Z) (J.adjoint v) hZ hJv)

theorem fluxDerivative_smul_pos (p t : ℝ) (ht : 0 < t) (q : E) (hq : q ≠ 0) :
    fluxDerivative p 1 (t • q) = t ^ (p - 2) • fluxDerivative p 1 q := by
  have htq : t • q ≠ 0 := smul_ne_zero ht.ne' hq
  have hfun : (fun a : E => flux p 1 (t • a)) = fun a => t ^ (p - 1) • flux p 1 a :=
    funext (fun a => flux_smul_of_pos p 1 t a ht)
  have hl := (hasFDerivAt_flux p 1 (t • q) htq).comp q
    ((t • ContinuousLinearMap.id ℝ E).hasFDerivAt)
  change HasFDerivAt (fun a : E => flux p 1 (t • a)) _ q at hl
  rw [hfun] at hl
  have hr := (hasFDerivAt_flux p 1 q hq).const_smul (t ^ (p - 1))
  have hD := hl.unique hr
  have hscalar : t⁻¹ * t ^ (p - 1) = t ^ (p - 2) := by
    calc
      _ = t ^ (p - 1) / t := by ring
      _ = t ^ (p - 1) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ ((p - 1) - 1) := (Real.rpow_sub ht _ _).symm
      _ = _ := by congr 1; ring
  apply ContinuousLinearMap.ext
  intro v
  have hvalue := congrArg (fun L : E →L[ℝ] E => L v) hD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hvalue
  calc
    _ = t⁻¹ • (t • fluxDerivative p 1 (t • q) v) := by
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = t⁻¹ • (t ^ (p - 1) • fluxDerivative p 1 q v) := congrArg (fun a : E => t⁻¹ • a) hvalue
    _ = _ := by rw [smul_smul, hscalar]; rfl

theorem transformedFluxDerivative_at_rescaled_profile (p γ j R : ℝ) (hR : 0 < R)
    (J : E →L[ℝ] E) (Z Q : E) (hQ : Q ≠ 0) (hidentity : J.adjoint Z = R⁻¹ • Q) :
    transformedFluxDerivative p γ j J Z =
      (γ / j * R ^ (2 - p)) • J.comp ((fluxDerivative p 1 Q).comp J.adjoint) := by
  have hpower : (R⁻¹) ^ (p - 2) = R ^ (2 - p) := by
    rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
    congr 1
    ring
  unfold transformedFluxDerivative
  rw [hidentity, fluxDerivative_smul_pos p R⁻¹ (inv_pos.mpr hR) Q hQ, hpower]
  apply ContinuousLinearMap.ext
  intro v
  simp [smul_smul]

end

end WeightedCalderon.Profile
