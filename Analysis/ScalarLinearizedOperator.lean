module

public import WeightedDivergenceTest
public import DiagonalModelDivergence
public import ScaledPhaseCalculus

/-!
# Literal scalar form and weight normalization of the transformed operator

The scalar formula uses actual Fréchet coordinate derivatives.  Its
agreement with the compact-test operator and its logarithmic weight term
are proved by the genuine chain and product rules.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def shiftedScalarRow (h : ℝ) (a : Fin n) (A : Fin n → Fin n → Space n → ℝ)
    (f : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ := by
  classical
  exact ∑ j, A i j x * (h * coordinateDerivative j f x + (if j = a then 1 else 0) * f x)

def shiftedScalarDivergence (h : ℝ) (a : Fin n) (l : Fin n → Space n → ℝ)
    (A : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, (h * coordinateDerivative i (shiftedScalarRow h a A f i) x +
    l i x * shiftedScalarRow h a A f i x)

theorem shiftedScalarRow_contDiff (h : ℝ) (a : Fin n)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (shiftedScalarRow h a A f i) := by
  classical
  exact ContDiff.sum (fun j hj => (hA i j).mul
    ((contDiff_const.mul (coordinateDerivative_contDiff j f hf)).add (contDiff_const.mul hf)))

theorem shiftedWeightedDivergenceTest_apply_scalar (h : ℝ) (a : Fin n)
    (l : Fin n → Space n → ℝ) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (φ : SmoothTest Ω) (x : Space n) :
    shiftedWeightedDivergenceTest h a l hl A hA φ x =
      shiftedScalarDivergence h a l A (φ : Space n → ℝ) x := by
  classical
  let row (i : Fin n) : SmoothTest Ω :=
    ∑ j, multiplier (A i j) (hA i j)
      (h • coordinateTestDerivative j φ + (if j = a then (1 : ℝ) else 0) • φ)
  have hrow (i) : (row i : Space n → ℝ) = shiftedScalarRow h a A (φ : Space n → ℝ) i := by
    funext y
    simp only [row, FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, multiplier_apply, smul_eq_mul, shiftedScalarRow,
      coordinateTestDerivative_apply, derivative_apply, coordinateDerivative]
  have hexpand : shiftedWeightedDivergenceTest h a l hl A hA φ =
      ∑ i, (h • coordinateTestDerivative i (row i) + multiplier (l i) (hl i) (row i)) := by
    simp only [shiftedWeightedDivergenceTest, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, row]
  rw [hexpand]
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    coordinateTestDerivative_apply, derivative_apply, multiplier_apply, smul_eq_mul]
  unfold shiftedScalarDivergence coordinateDerivative
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrow i]

def logarithmicLeftDrift (p h : ℝ) (a : Fin n) (b : Space n → ℝ) (i : Fin n) : Space n → ℝ :=
  fun x => modelLeftDrift p a i x + h * coordinateDerivative i b x

theorem logarithmicLeftDrift_contDiff (p h : ℝ) (a : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (i : Fin n) :
    ContDiff ℝ ∞ (logarithmicLeftDrift p h a b i) :=
  (modelLeftDrift_contDiff p a i).add (contDiff_const.mul (coordinateDerivative_contDiff i b hb))

def exponentialWeightedScalarDivergence (p h : ℝ) (a : Fin n) (b : Space n → ℝ)
    (A : Fin n → Fin n → Space n → ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  Real.exp (-b x) * ∑ i,
    (h * coordinateDerivative i (fun y => Real.exp (b y) * shiftedScalarRow h a A f i y) x +
      modelLeftDrift p a i x * Real.exp (b x) * shiftedScalarRow h a A f i x)

theorem coordinateDerivative_exp_mul (h : ℝ) (i : Fin n)
    (b f : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (x : Space n) :
    h * coordinateDerivative i (fun y => Real.exp (b y) * f y) x =
      Real.exp (b x) * (h * coordinateDerivative i f x + h * coordinateDerivative i b x * f x) := by
  have hd := ((hb.differentiable (by simp) x).hasFDerivAt.exp).mul
    (hf.differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (fun y => Real.exp (b y) * f y) _ x at hd
  unfold coordinateDerivative
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem exponentialWeightedScalarDivergence_eq (p h : ℝ) (a : Fin n)
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b)
    (A : Fin n → Fin n → Space n → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space n) :
    exponentialWeightedScalarDivergence p h a b A f x =
      shiftedScalarDivergence h a (logarithmicLeftDrift p h a b) A f x := by
  classical
  unfold exponentialWeightedScalarDivergence shiftedScalarDivergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coordinateDerivative_exp_mul h i b _ hb (shiftedScalarRow_contDiff h a A hA f hf i) x]
  unfold logarithmicLeftDrift
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero (b x)]
  <;> ring

end

end WeightedCalderon.CompactTest
