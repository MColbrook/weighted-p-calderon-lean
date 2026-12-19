module

public import LeadingJacobian
public import Proof.CalderonN.Piola

/-!
# Actual Piola pushforward through a smooth Euclidean diffeomorphism

Reuse/attribution: `CalderonN.coordinateFluxDivergence_signedPiolaFlux`
from the reviewed `catalin-carstea/openai-calderon-lean` port. Its source
records adaptation from Proposition 5.3 release
f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8.
The existing proof performs the actual adjugate-derivative cancellations.
The new proof below identifies its coordinates, Jacobian and inverse with
the actual corrected maps rather than assuming a Piola theorem field.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Function
open scoped ContDiff

noncomputable section

variable {d : ℕ} [NeZero d]

theorem calderon_axis_eq_basis (i : Fin d) :
    CalderonN.axis i = EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j
  simp [CalderonN.axis, EuclideanSpace.basisFun_apply]

theorem calderon_coordinateDivergence_eq (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : CalderonN.coordinateFluxDivergence Z x = euclideanDivergence Z x := by
  unfold CalderonN.coordinateFluxDivergence CalderonN.coordDeriv euclideanDivergence
  simp_rw [calderon_axis_eq_basis]

theorem homeomorph_fderiv_comp_inverse
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (he : ContDiff ℝ ∞ (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hei : ContDiff ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ _ := by
  have hd := ((he.differentiable (by simp) (e.symm y)).hasFDerivAt).comp y
    ((hei.differentiable (by simp) y).hasFDerivAt)
  have heq : (fun x => e (e.symm x)) = id := funext e.apply_symm_apply
  change HasFDerivAt (fun x => e (e.symm x)) _ y at hd
  rw [heq] at hd
  exact hd.unique (hasFDerivAt_id y)

theorem homeomorph_coordinateJacobian_inverse_products
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (he : ContDiff ℝ ∞ (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hei : ContDiff ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    CalderonN.coordinateJacobian e (e.symm y) * CalderonN.coordinateJacobian e.symm y = 1 ∧
      CalderonN.coordinateJacobian e.symm y * CalderonN.coordinateJacobian e (e.symm y) = 1 := by
  constructor
  · rw [CalderonN.coordinateJacobian, CalderonN.coordinateJacobian,
      ← CalderonN.coordinateMatrix_comp, homeomorph_fderiv_comp_inverse e he hei y,
      CalderonN.coordinateMatrix_id]
  · have hd := homeomorph_fderiv_comp_inverse e.symm hei he (e.symm y)
    simp only [Homeomorph.symm_symm, e.apply_symm_apply] at hd
    rw [CalderonN.coordinateJacobian, CalderonN.coordinateJacobian,
      ← CalderonN.coordinateMatrix_comp, hd, CalderonN.coordinateMatrix_id]

def diffeomorphFluxPushforward
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((fderiv ℝ e (e.symm y)).det)⁻¹ • fderiv ℝ e (e.symm y) (Z (e.symm y))

theorem signedPiolaFlux_inverse_eq_pushforward
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (he : ContDiff ℝ ∞ (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hei : ContDiff ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    CalderonN.signedPiolaFlux e.symm Z y = diffeomorphFluxPushforward e Z y := by
  let A := CalderonN.coordinateJacobian e (e.symm y)
  let B := CalderonN.coordinateJacobian e.symm y
  obtain ⟨hAB, hBA⟩ := homeomorph_coordinateJacobian_inverse_products e he hei y
  have hdet : A.det * B.det = 1 := by
    change (CalderonN.coordinateJacobian e (e.symm y)).det *
      (CalderonN.coordinateJacobian e.symm y).det = 1
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hA : A.det ≠ 0 := by intro hz; rw [hz, zero_mul] at hdet; norm_num at hdet
  have hB : B.det ≠ 0 := by intro hz; rw [hz, mul_zero] at hdet; norm_num at hdet
  have hdetB : B.det = A.det⁻¹ := by
    calc
      _ = (A.det⁻¹ * A.det) * B.det := by rw [inv_mul_cancel₀ hA, one_mul]
      _ = _ := by rw [mul_assoc, hdet, mul_one]
  have hBinv : B⁻¹ = A := Matrix.inv_eq_left_inv hAB
  have hAdj : B.adjugate = B.det • B⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hB, one_smul]
  have hcoord := CalderonN.coordinateMatrix_mulVec (fderiv ℝ e (e.symm y)) (Z (e.symm y))
  change WithLp.toLp 2 (Matrix.mulVec B.adjugate (fun i => Z (e.symm y) i)) = _
  rw [hAdj, hdetB, hBinv, Matrix.smul_mulVec]
  ext i
  have hi := congrFun hcoord i
  have hdetA : A.det = (fderiv ℝ e (e.symm y)).det :=
    CalderonN.coordinateMatrix_det_eq _
  simpa only [diffeomorphFluxPushforward, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hdetA] using!
    congrArg (fun r : ℝ => A.det⁻¹ * r) hi

theorem divergence_diffeomorphFluxPushforward
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (he : ContDiff ℝ ∞ (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hei : ContDiff ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (hZ : DifferentiableAt ℝ Z (e.symm y)) :
    euclideanDivergence (diffeomorphFluxPushforward e Z) y =
      ((fderiv ℝ e (e.symm y)).det)⁻¹ * euclideanDivergence Z (e.symm y) := by
  obtain ⟨hAB, hBA⟩ := homeomorph_coordinateJacobian_inverse_products e he hei y
  have hdet := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hA : (CalderonN.coordinateJacobian e (e.symm y)).det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hdet
    norm_num at hdet
  have hB : (CalderonN.coordinateJacobian e.symm y).det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet
    norm_num at hdet
  have hdetB : (CalderonN.coordinateJacobian e.symm y).det =
      (CalderonN.coordinateJacobian e (e.symm y)).det⁻¹ := by
    calc
      _ = ((CalderonN.coordinateJacobian e (e.symm y)).det⁻¹ *
          (CalderonN.coordinateJacobian e (e.symm y)).det) *
          (CalderonN.coordinateJacobian e.symm y).det := by rw [inv_mul_cancel₀ hA, one_mul]
      _ = _ := by rw [mul_assoc, hdet, mul_one]
  have hfun : diffeomorphFluxPushforward e Z = CalderonN.signedPiolaFlux e.symm Z :=
    funext (fun x => (signedPiolaFlux_inverse_eq_pushforward e he hei Z x).symm)
  rw [hfun, ← calderon_coordinateDivergence_eq,
    CalderonN.coordinateFluxDivergence_signedPiolaFlux e.symm Z hei y hZ hB,
    hdetB, calderon_coordinateDivergence_eq, CalderonN.coordinateJacobian,
    CalderonN.coordinateMatrix_det_eq]

theorem correctedFluxPushforward_divergence (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (Z : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (y : EuclideanSpace ℝ (Fin (n + 2)))
    (hZ : DifferentiableAt ℝ Z (correctedFlattenInverse n p hp ell theta C h hh hsmall y)) :
    euclideanDivergence (fun z =>
      ((fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh hsmall z)).det)⁻¹ •
      fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh hsmall z)
        (Z (correctedFlattenInverse n p hp ell theta C h hh hsmall z))) y =
      ((fderiv ℝ (correctedFlatten n p hp h ell theta)
        (correctedFlattenInverse n p hp ell theta C h hh hsmall y)).det)⁻¹ *
        euclideanDivergence Z (correctedFlattenInverse n p hp ell theta C h hh hsmall y) := by
  exact divergence_diffeomorphFluxPushforward (correctedFlattenHomeomorph n p hp ell theta C h hh hsmall)
    (correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth)
    (correctedFlattenInverse_contDiff n p hp ell theta C h hh hsmall) Z y hZ

end

end WeightedCalderon.Profile
