module

public import C1WeightedFluxAdjoint
public import WaveWeightedWeakEquation
public import PDE.FDeriv.Operators

/-!
# The genuine quotient rule in the normalized flux weak test

The weak test φ/q is differentiated by the actual Fréchet chain/product
rules. The identity gives exactly the shifted weighted divergence drift,
h(∂q)/q + (p-1)e_a, without an assumed normalization formula.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

theorem fderiv_eq_sum_coordinateDerivative (g : Space n → ℝ) (x v : Space n) :
    fderiv ℝ g x v = ∑ i : Fin n, coordinateDerivative i g x * v i := by
  simpa only [PDE.partialDeriv, coordinateDerivative, EuclideanSpace.basisFun_apply] using
    PDE.fderiv_apply_eq_sum_partialDeriv_mul g x v

theorem inner_gradient_quotient (q φ : Space n → ℝ) (x V : Space n)
    (hq : DifferentiableAt ℝ q x) (hφ : DifferentiableAt ℝ φ x) (hqn : q x ≠ 0) :
    ⟪V, gradient (fun y => φ y / q y) x⟫_ℝ =
      (fderiv ℝ φ x V * q x - φ x * fderiv ℝ q x V) / (q x) ^ 2 := by
  have hci := (hasFDerivAt_inv hqn).comp x hq.hasFDerivAt
  have hd := hφ.hasFDerivAt.mul hci
  have heq : (fun y => φ y / q y) =ᶠ[nhds x] fun y => φ y * (q y)⁻¹ :=
    Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _
  have hdq := hd.congr_of_eventuallyEq heq
  rw [real_inner_comm, inner_gradient_left, hdq.fderiv]
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp [hqn]
  <;> ring

def normalizedWeakDrift (p h : ℝ) (a : Fin n) (q : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  h * (coordinateDerivative i q x / q x) + if i = a then p - 1 else 0

theorem normalizedWeakDrift_contDiff (p h : ℝ) (a : Fin n) (q : Space n → ℝ)
    (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0) (i : Fin n) :
    ContDiff ℝ ∞ (normalizedWeakDrift p h a q i) := by
  have hconst : ContDiff ℝ ∞ (fun _ : Space n => h) := contDiff_const
  exact (hconst.mul ((coordinateDerivative_contDiff i q hq).div hq hqn)).add contDiff_const

theorem normalizedFlux_quotient_test_identity (p h : ℝ) (a : Fin n)
    (q φ : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hφ : ContDiff ℝ ∞ φ)
    (x V : Space n) (hqn : q x ≠ 0) :
    -⟪q x • V, h • gradient (fun y => φ y / q y) x -
      ((p - 1) * (φ x / q x)) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ =
        ∑ i : Fin n, V i * (-h * coordinateDerivative i φ x + normalizedWeakDrift p h a q i x * φ x) := by
  have hsum : (∑ i : Fin n, V i *
      (-h * coordinateDerivative i φ x + normalizedWeakDrift p h a q i x * φ x)) =
      -h * (∑ i : Fin n, coordinateDerivative i φ x * V i) +
      (h * φ x / q x) * (∑ i : Fin n, coordinateDerivative i q x * V i) +
      (p - 1) * φ x * V a := by
    calc
      _ = ∑ i : Fin n, ((-h) * (coordinateDerivative i φ x * V i) +
          (h * φ x / q x) * (coordinateDerivative i q x * V i) +
          if i = a then (p - 1) * φ x * V i else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hia : i = a <;> simp only [normalizedWeakDrift, hia, ↓reduceIte] <;> ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, ← fderiv_eq_sum_coordinateDerivative, ← fderiv_eq_sum_coordinateDerivative]
  simp only [inner_sub_right, inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial,
    EuclideanSpace.inner_basisFun_real]
  rw [inner_gradient_quotient q φ x V (hq.differentiable (by simp) x) (hφ.differentiable (by simp) x) hqn]
  field_simp [hqn]
  <;> ring

end WeightedCalderon.CompactTest
