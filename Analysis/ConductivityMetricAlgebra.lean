module

public import NumeralContext
public import Proof.CalderonN.MetricDivergence

/-!
# The actual metric associated with a positive definite conductivity tensor

For dimension d>2 the metric is det(A)^(1/(d-2)) A^(-1).
Its Riemannian density times its inverse is proved equal to A, with
no metric/PDE identity supplied as a field or hypothesis.
Author: Codex AI. Matrix and real-power algebra
reuse Mathlib; coordinate metric/divergence definitions reuse the attributed
OpenAICalderon selected port, immutable commit 606ebcb3305a1780744151f8455e6ab81243e8fc.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Matrix
open scoped ContDiff

variable {n : ℕ}

def conductivityScale (A : CalderonN.Mat n) : ℝ :=
  A.det ^ (1 / ((n : ℝ) - 2))

def conductivityMetric (A : CalderonN.Mat n) : CalderonN.Mat n :=
  conductivityScale A • A⁻¹

theorem conductivityScale_pos (A : CalderonN.Mat n) (hA : A.PosDef) :
    0 < conductivityScale A := Real.rpow_pos_of_pos hA.det_pos _

theorem conductivityScale_eq_exp (A : CalderonN.Mat n) (hA : A.PosDef) :
    conductivityScale A = Real.exp (Real.log A.det / ((n : ℝ) - 2)) := by
  rw [conductivityScale, Real.rpow_def_of_pos hA.det_pos]
  congr 1
  ring

theorem conductivityMetric_posDef (A : CalderonN.Mat n) (hA : A.PosDef) :
    (conductivityMetric A).PosDef := hA.inv.smul (conductivityScale_pos A hA)

set_option maxHeartbeats 1500000 in
theorem det_conductivityMetric (hn : 2 < n) (A : CalderonN.Mat n) (hA : A.PosDef) :
    (conductivityMetric A).det = conductivityScale A ^ 2 := by
  have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) - 2 ≠ 0 := (sub_pos.mpr hnR).ne'
  have hAI : (A⁻¹).det = A.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hExp : A.det⁻¹ = Real.exp (-Real.log A.det) := by rw [Real.exp_neg, Real.exp_log hA.det_pos]
  rw [conductivityMetric, Matrix.det_smul, Fintype.card_fin, hAI,
    conductivityScale_eq_exp A hA, hExp]
  simp only [← Real.exp_nat_mul]
  rw [← Real.exp_add]
  congr 1
  field_simp [hden] <;> ring

theorem sqrt_det_conductivityMetric (hn : 2 < n) (A : CalderonN.Mat n) (hA : A.PosDef) :
    Real.sqrt (conductivityMetric A).det = conductivityScale A := by
  rw [det_conductivityMetric hn A hA, Real.sqrt_sq (conductivityScale_pos A hA).le]

theorem inv_conductivityMetric (A : CalderonN.Mat n) (hA : A.PosDef) :
    (conductivityMetric A)⁻¹ = (conductivityScale A)⁻¹ • A := by
  have hs := conductivityScale_pos A hA
  have hInv : (conductivityScale A • A⁻¹)⁻¹ = (conductivityScale A)⁻¹ • A⁻¹⁻¹ :=
    Matrix.inv_smul' _ (Units.mk0 (conductivityScale A) hs.ne') (isUnit_iff_ne_zero.mpr hA.inv.det_pos.ne')
  rw [conductivityMetric, hInv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]

theorem density_inverse_eq_conductivity (hn : 2 < n) (A : CalderonN.Mat n) (hA : A.PosDef) :
    Real.sqrt (conductivityMetric A).det • (conductivityMetric A)⁻¹ = A := by
  rw [sqrt_det_conductivityMetric hn A hA, inv_conductivityMetric A hA, smul_smul,
    mul_inv_cancel₀ (conductivityScale_pos A hA).ne', one_smul]

end WeightedCalderon.ConductivityMetric
