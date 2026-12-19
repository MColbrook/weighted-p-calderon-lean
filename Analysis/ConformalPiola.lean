module

public import ConformalScalarGauge
public import LocalMetricPullback

/-!
# The actual Piola equation for conformal coordinate rows

The row is the true Frechet adjoint applied to a coordinate basis vector.
Its norm, cofactor identity and genuine n-flux divergence equation are
proved from the conformal Jacobian. The divergence proof reuses the actual
ported Piola identity, not a supplied n-harmonicity certificate. Positive
orientation is displayed here; deriving it from the overlap or boundary
side is a separate geometric step. Author: Codex AI.
Attribution: pinned Mathlib matrix/adjoint calculus and the recorded
OpenAICalderon Piola proof at commit 606ebcb3305a1780744151f8455e6ab81243e8fc.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

def coordinateRow (F : Space n → Space n) (j : Fin n) (x : Space n) : Space n :=
  (fderiv ℝ F x).adjoint (CalderonN.axis j)

theorem coordinateRow_apply (F : Space n → Space n) (j i : Fin n) (x : Space n) :
    coordinateRow F j x i = CalderonN.coordinateJacobian F x j i := by
  have he := congrArg (fun M : CalderonN.Mat n ↦ M i j)
    (coordinateMatrix_adjoint (fderiv ℝ F x))
  simpa only [CalderonN.coordinateMatrix_apply,Matrix.transpose_apply,
    CalderonN.coordinateJacobian,coordinateRow] using he

theorem coordinateRow_norm_of_conformal (F : Space n → Space n) (j : Fin n) (x : Space n)
    (scale : ℝ) (hs : 0 < scale)
    (hM : CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
      scale ^ 2 • (1 : CalderonN.Mat n)) : ‖coordinateRow F j x‖ = scale := by
  let D := fderiv ℝ F x
  have he : D.comp D.adjoint = scale ^ 2 • ContinuousLinearMap.id ℝ (Space n) := by
    apply coordinateMatrix_injective
    simpa only [CalderonN.coordinateMatrix_comp,coordinateMatrix_adjoint,coordinateMatrix_smul,
      CalderonN.coordinateMatrix_id,CalderonN.coordinateJacobian,D] using hM
  have hD (v : Space n) : D (D.adjoint v) = scale ^ 2 • v :=
    congrArg (fun T : Space n →L[ℝ] Space n ↦ T v) he
  have hnorm := norm_adjoint_of_conformal D scale hs hD (CalderonN.axis j)
  simpa [coordinateRow,D,CalderonN.axis] using hnorm

set_option maxHeartbeats 1500000 in
theorem conformal_row_flux_eq_cofactor (F : Space n → Space n) (x : Space n)
    (scale : ℝ) (hs : 0 < scale)
    (hM : CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
      scale ^ 2 • (1 : CalderonN.Mat n))
    (hdet : 0 < (CalderonN.coordinateJacobian F x).det) (j i : Fin n) :
    flux (n : ℝ) 1 (coordinateRow F j x) i =
      (CalderonN.coordinateJacobian F x).adjugate i j := by
  let J := CalderonN.coordinateJacobian F x
  have hInv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne')
  have hT : Jᵀ = scale ^ 2 • J⁻¹ := by
    calc
      _ = (J⁻¹ * J) * Jᵀ := by rw [hInv,one_mul]
      _ = J⁻¹ * (J * Jᵀ) := Matrix.mul_assoc _ _ _
      _ = J⁻¹ * (scale ^ 2 • (1 : CalderonN.Mat n)) := congrArg (fun M ↦ J⁻¹ * M) hM
      _ = _ := by rw [Matrix.mul_smul,mul_one]
  have hAdj : J.adjugate = J.det • J⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv',smul_smul,mul_inv_cancel₀ hdet.ne',one_smul]
  have he : scale ^ 2 * J.adjugate i j = J.det * J j i := by
    have ht := congrArg (fun M : CalderonN.Mat n ↦ M i j) hT
    simp only [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] at ht
    rw [hAdj]
    simp only [Matrix.smul_apply,smul_eq_mul]
    nlinarith [ht]
  have hd : J.det = scale ^ n := by
    rw [← abs_of_pos hdet]
    exact abs_det_of_conformal_matrix J scale hs hM
  change (1 * ‖coordinateRow F j x‖ ^ ((n : ℝ)-2)) * coordinateRow F j x i = _
  rw [one_mul,coordinateRow_norm_of_conformal F j x scale hs hM,coordinateRow_apply,
    Real.rpow_sub hs,Real.rpow_natCast,Real.rpow_two]
  change (scale ^ n / scale ^ 2) * J j i = J.adjugate i j
  rw [hd] at he
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero 2 hs.ne')).mpr
  simpa only [mul_comm] using he.symm

set_option maxHeartbeats 1500000 in
theorem conformal_coordinate_flux_divergence (U : Set (Space n)) (hU : IsOpen U)
    (F : Space n → Space n) (hF : ContDiff ℝ ∞ F)
    (hconf : ∀ x ∈ U, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hdet : ∀ x ∈ U, 0 < (CalderonN.coordinateJacobian F x).det)
    (x : Space n) (hx : x ∈ U) (j : Fin n) :
    CalderonN.coordinateFluxDivergence (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y)) x = 0 := by
  have he : (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y)) =ᶠ[𝓝 x]
      (fun y ↦ WithLp.toLp 2 (fun i ↦ (CalderonN.coordinateJacobian F y).adjugate i j)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    obtain ⟨scale,hs,hM⟩ := hconf y hy
    ext i
    exact conformal_row_flux_eq_cofactor F y scale hs hM (hdet y hy) j i
  rw [CalderonN.coordinateFluxDivergence_congr_germ he]
  exact CalderonN.coordinateJacobian_adjugate_column_divergence F hF x (hdet x hx).ne' j

end WeightedCalderon.ConductivityMetric
