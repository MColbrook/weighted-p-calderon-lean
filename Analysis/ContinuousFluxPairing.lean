module

public import WeakPiolaC1Amplitude
public import NormalizedFluxLocality

/-!
# Integrability of the actual normalized C¹ nonlinear flux tests

Continuity of the p-flux holds throughout p>1, including at a zero
perturbed gradient when p<2. Compact smooth quotient tests therefore
have integrable flux pairings without a classical flux derivative.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option maxHeartbeats 800000 in
theorem normalizedVectorFluxTestIntegrand_integrable_of_continuous
    (p h : ℝ) (axis : Fin n) (q : Space n → ℝ)
    (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F : Space n → Space n) (hF : Continuous F) (φ : SmoothTest Ω) :
    Integrable (normalizedVectorFluxTestIntegrand p h axis q F φ) volume := by
  classical
  let R (i : Fin n) : SmoothTest Ω :=
    (-h) • coordinateTestDerivative i φ +
      multiplier (normalizedWeakDrift p h axis q i)
        (normalizedWeakDrift_contDiff p h axis q hq hqn i) φ
  have hpoint (x : Space n) : normalizedVectorFluxTestIntegrand p h axis q F φ x =
      ∑ i : Fin n, (F x i / q x) * R i x := by
    let V : Space n := (q x)⁻¹ • F x
    have hqV : q x • V = F x := by
      dsimp only [V]
      rw [smul_smul, mul_inv_cancel₀ (hqn x), one_smul]
    have hid := normalizedFlux_quotient_test_identity p h axis q
      (φ : Space n → ℝ) hq φ.contDiff x V (hqn x)
    rw [hqV] at hid
    simpa only [normalizedVectorFluxTestIntegrand, R, V, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, multiplier_apply, coordinateTestDerivative_apply,
      derivative_apply, PiLp.smul_apply, smul_eq_mul, coordinateDerivative,
      div_eq_mul_inv, mul_comm] using! hid
  have hterms (i : Fin n) : Integrable (fun x : Space n => (F x i / q x) * R i x) volume := by
    have hFi : Continuous (fun x => F x i) := by
      simpa only [Function.comp_def, waveCoordinate_apply] using! (waveCoordinate i).continuous.comp hF
    exact functionPairing_integrable _ (hFi.div hq.continuous hqn) (R i)
  exact (integrable_finsetSum _ (fun i _ => hterms i)).congr
    (Filter.Eventually.of_forall fun x => (hpoint x).symm)

end WeightedCalderon.CompactTest

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

theorem actualTransformedRelativeFlux_continuous_of_contDiff_one
    (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : h ≠ 0) (hs : |h| < C.radius)
    (f : Space (n + 2) → ℝ) (hf : ContDiff ℝ 1 f) :
    Continuous (actualTransformedRelativeFlux p hp ell theta C c h hh hs f) := by
  let X := correctedFlattenInverse n p hp ell theta C h hh hs
  let J := fun y => fderiv ℝ (correctedFlatten n p hp h ell theta) (X y)
  have hX : ContDiff ℝ ∞ X := correctedFlattenInverse_contDiff n p hp ell theta C h hh hs
  have hMap := correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth
  have hJ : ContDiff ℝ ∞ J := (hMap.fderiv_right (by simp)).comp hX
  have hj : ContDiff ℝ ∞ (fun y => (J y).det) := contDiff_endomorphism_det n J hJ
  exact continuous_transformedFlux_field p hp (fun y => Real.exp (c (X y)))
    (fun y => (J y).det) (hc.comp hX).exp.continuous hj.continuous
    J hJ.continuous (relativeGradient 0 h f) (relativeGradient_continuous_of_contDiff_one h 0 f hf)
    (fun y => (correctedFlatten_det_pos n p hp ell theta C h hh hs (X y)).ne')


end WeightedCalderon.Profile
