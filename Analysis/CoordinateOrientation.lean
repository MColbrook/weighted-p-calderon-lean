module

public import CorrectedSlowCoordinates
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual positive Jacobian of the corrected slow coordinates

Invertibility throughout the straight-line derivative homotopy is proved
from the norm bound. The determinant therefore keeps the positive sign
of the identity, by Mathlib's kernel-checked intermediate value theorem.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Function
open scoped ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem id_add_injective_of_norm_le_half (A : E →L[ℝ] E) (hA : ‖A‖ ≤ (1 / 2 : ℝ)) :
    Injective ((ContinuousLinearMap.id ℝ E) + A : E →L[ℝ] E) := by
  intro v w hvw
  let u := v - w
  have hu : u + A u = 0 := by
    change ((ContinuousLinearMap.id ℝ E) + A) (v - w) = 0
    rw [map_sub, hvw, sub_self]
  have hnorm : ‖u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    calc
      _ = ‖A u‖ := by simpa only [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left hu)
      _ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (norm_nonneg u)
  have huzero : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact sub_eq_zero.mp (norm_eq_zero.mp huzero)

theorem det_id_add_ne_zero_of_norm_le_half (A : E →L[ℝ] E) (hA : ‖A‖ ≤ (1 / 2 : ℝ)) :
    ((ContinuousLinearMap.id ℝ E) + A).det ≠ 0 := by
  have hi := id_add_injective_of_norm_le_half A hA
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective ((ContinuousLinearMap.id ℝ E) + A)
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  exact e.toLinearEquiv.isUnit_det'.ne_zero

theorem det_id_add_pos_of_norm_le_half (A : E →L[ℝ] E) (hA : ‖A‖ ≤ (1 / 2 : ℝ)) :
    0 < ((ContinuousLinearMap.id ℝ E) + A).det := by
  let f : ℝ → ℝ := fun t => ((ContinuousLinearMap.id ℝ E) + t • A).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    apply det_id_add_ne_zero_of_norm_le_half
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg A)).trans (by simpa using hA)
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul, add_zero]
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have hf1 : f 1 = ((ContinuousLinearMap.id ℝ E) + A).det := by simp [f]
  rw [← hf1]
  by_contra hpos
  have hmem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨le_of_not_gt hpos, by rw [hf0]; norm_num⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf.continuousOn hmem
  exact hne t ht hzero

namespace SlowCoordinateControl

variable {ι : Type} [Fintype ι] {a b : ι} {ell theta : EuclideanSpace ℝ ι × ℝ → ℝ}

theorem correctedSlowMap_det_pos (C : SlowCoordinateControl a b ell theta)
    (h : ℝ) (hh : |h| < C.radius) (x : EuclideanSpace ℝ ι) :
    0 < (fderiv ℝ (correctedSlowMap h a b ell theta) x).det := by
  have hP := slowCoordinatePerturbation_contDiff h a b ell theta C.ell_smooth C.theta_smooth
  have hd := (hasFDerivAt_id x).add ((hP.differentiable (by simp) x).hasFDerivAt)
  have hd' : HasFDerivAt (correctedSlowMap h a b ell theta)
      ((ContinuousLinearMap.id ℝ _) + fderiv ℝ (slowCoordinatePerturbation h a b ell theta) x) x := by
    simpa only [correctedSlowMap, Pi.add_def, id_eq] using! hd
  rw [hd'.fderiv]
  exact det_id_add_pos_of_norm_le_half _ (C.derivative_bound h hh x)

end SlowCoordinateControl

end

end WeightedCalderon.Profile
