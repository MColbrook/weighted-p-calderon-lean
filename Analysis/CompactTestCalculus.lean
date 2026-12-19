module

public import CompactTestPairing
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differential algebra on the actual compact test space

All derivatives are the actual Mathlib Frechet derivatives of the actual
smooth compactly supported functions. Mixed derivatives commute by Mathlib's
proved symmetry of the second derivative. The pairing is the literal
Lebesgue integral from CompactTestPairing.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem pairing_add_left (φ ψ ξ : SmoothTest Ω) :
    pairing (φ + ψ) ξ = pairing φ ξ + pairing ψ ξ := by
  unfold pairing
  change (∫ x : Space n, (φ x + ψ x) * ξ x) = _
  simp only [add_mul]
  exact integral_add (pairing_integrable φ ξ) (pairing_integrable ψ ξ)

theorem pairing_smul_left (c : ℝ) (φ ψ : SmoothTest Ω) :
    pairing (c • φ) ψ = c * pairing φ ψ := by
  unfold pairing
  change (∫ x : Space n, (c * φ x) * ψ x) = _
  simp only [mul_assoc]
  exact integral_const_mul c _

theorem pairing_add_right (φ ψ ξ : SmoothTest Ω) :
    pairing φ (ψ + ξ) = pairing φ ψ + pairing φ ξ := by
  rw [pairing_symm φ, pairing_add_left, pairing_symm ψ φ, pairing_symm ξ φ]

theorem pairing_smul_right (c : ℝ) (φ ψ : SmoothTest Ω) :
    pairing φ (c • ψ) = c * pairing φ ψ := by
  rw [pairing_symm φ, pairing_smul_left, pairing_symm ψ φ]

theorem pairing_sub_left (φ ψ ξ : SmoothTest Ω) :
    pairing (φ - ψ) ξ = pairing φ ξ - pairing ψ ξ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ψ, pairing_add_left, pairing_smul_left]
  ring

theorem pairing_neg_left (φ ψ : SmoothTest Ω) :
    pairing (-φ) ψ = -pairing φ ψ := by
  rw [← neg_one_smul ℝ φ, pairing_smul_left]
  ring

theorem derivative_derivative_apply (v w : Space n) (φ : SmoothTest Ω) (x : Space n) :
    derivative v (derivative w φ) x = fderiv ℝ (fderiv ℝ (φ : Space n → ℝ)) x v w := by
  rw [derivative_apply]
  have heq : ((derivative w φ : SmoothTest Ω) : Space n → ℝ) =
      fun y => fderiv ℝ (φ : Space n → ℝ) y w := funext (derivative_apply w φ)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ (φ : Space n → ℝ)) :=
    φ.contDiff.fderiv_right (by simp)
  rw [heq, fderiv_clm_apply
    (hdf.differentiable (by simp) x)
    (differentiableAt_const w)]
  simp

theorem derivative_commute (v w : Space n) (φ : SmoothTest Ω) :
    derivative v (derivative w φ) = derivative w (derivative v φ) := by
  ext x
  simp only [derivative_derivative_apply]
  exact φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) v w

theorem derivative_comp_commute (v w : Space n) :
    (derivative v : SmoothTest Ω →L[ℝ] SmoothTest Ω).comp (derivative w) =
      (derivative w).comp (derivative v) := by
  apply ContinuousLinearMap.ext
  intro φ
  exact derivative_commute v w φ

theorem directionalDerivative_contDiff (v : Space n) (a : Space n → ℝ)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fun x => fderiv ℝ a x v) := by
  exact (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem derivative_multiplier (v : Space n) (a : Space n → ℝ)
    (ha : ContDiff ℝ ∞ a) (φ : SmoothTest Ω) :
    derivative v (multiplier a ha φ) =
      multiplier (fun x => fderiv ℝ a x v) (directionalDerivative_contDiff v a ha) φ +
        multiplier a ha (derivative v φ) := by
  ext x
  rw [derivative_apply]
  have heq : ((multiplier a ha φ : SmoothTest Ω) : Space n → ℝ) =
      fun y => a y * φ y := rfl
  rw [heq]
  change (fderiv ℝ (a * (φ : Space n → ℝ)) x) v = _
  rw [((ha.differentiable (by simp) x).hasFDerivAt.mul
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [derivative_apply, mul_comm, add_comm]

theorem pairing_derivative_twice (v : Space n) (φ ψ : SmoothTest Ω) :
    pairing (derivative v (derivative v φ)) ψ =
      pairing φ (derivative v (derivative v ψ)) := by
  have h₁ := pairing_derivative v (derivative v φ) ψ
  have h₂ := pairing_derivative v φ (derivative v ψ)
  linarith

theorem negative_laplacian_pairing_nonneg (v : Space n) (φ : SmoothTest Ω) :
    0 ≤ -pairing (derivative v (derivative v φ)) φ := by
  have h := pairing_derivative v (derivative v φ) φ
  rw [← h]
  exact pairing_self_nonneg (derivative v φ)

theorem derivative_multiplier_of_zero (v : Space n) (a : Space n → ℝ)
    (ha : ContDiff ℝ ∞ a) (hzero : ∀ x, fderiv ℝ a x v = 0) (φ : SmoothTest Ω) :
    derivative v (multiplier a ha φ) = multiplier a ha (derivative v φ) := by
  rw [derivative_multiplier]
  ext x
  change fderiv ℝ a x v * φ x + a x * derivative v φ x = a x * derivative v φ x
  rw [hzero]
  ring

theorem multiplier_commute (a b : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (φ : SmoothTest Ω) :
    multiplier a ha (multiplier b hb φ) = multiplier b hb (multiplier a ha φ) := by
  ext x
  change a x * (b x * φ x) = b x * (a x * φ x)
  ring

theorem pairing_weighted_twice_symmetric (v : Space n) (a : Space n → ℝ)
    (ha : ContDiff ℝ ∞ a) (hzero : ∀ x, fderiv ℝ a x v = 0) (φ ψ : SmoothTest Ω) :
    pairing (multiplier a ha (derivative v (derivative v φ))) ψ =
      pairing φ (multiplier a ha (derivative v (derivative v ψ))) := by
  rw [pairing_multiplier, pairing_derivative_twice,
    derivative_multiplier_of_zero v a ha hzero ψ,
    derivative_multiplier_of_zero v a ha hzero (derivative v ψ)]

theorem pairing_weighted_derivative_energy (v : Space n) (a : Space n → ℝ)
    (ha : ContDiff ℝ ∞ a) (hzero : ∀ x, fderiv ℝ a x v = 0) (φ : SmoothTest Ω) :
    -pairing (multiplier a ha (derivative v (derivative v φ))) φ =
      pairing (multiplier a ha (derivative v φ)) (derivative v φ) := by
  have h := pairing_derivative v (multiplier a ha (derivative v φ)) φ
  rw [derivative_multiplier_of_zero v a ha hzero] at h
  exact h.symm

theorem pairing_weighted_lower (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (c : ℝ) (hbound : ∀ x, c ≤ a x) (φ : SmoothTest Ω) :
    c * pairing φ φ ≤ pairing (multiplier a ha φ) φ := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_mono ((pairing_integrable φ φ).const_mul c)
    (pairing_integrable (multiplier a ha φ) φ)
  intro x
  change c * (φ x * φ x) ≤ (a x * φ x) * φ x
  nlinarith [mul_nonneg (sub_nonneg.mpr (hbound x)) (sq_nonneg (φ x))]

theorem pairing_zero_left (φ : SmoothTest Ω) : pairing (0 : SmoothTest Ω) φ = 0 := by
  change (∫ x : Space n, (0 : ℝ) * φ x) = 0
  simp

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → SmoothTest Ω)
    (φ : SmoothTest Ω) : pairing (∑ i ∈ s, f i) φ = ∑ i ∈ s, pairing (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pairing_zero_left]
  | @insert a s has ih => simp only [Finset.sum_insert has, pairing_add_left, ih]

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (f : ι → SmoothTest Ω)
    (φ : SmoothTest Ω) : pairing φ (∑ i ∈ s, f i) = ∑ i ∈ s, pairing φ (f i) := by
  rw [pairing_symm φ, pairing_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  exact pairing_symm (f i) φ

end

end WeightedCalderon.CompactTest
