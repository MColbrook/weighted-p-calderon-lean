module

public import ActualMetricGauge

/-!
# The actual scalar weight law under a matched metric isometry

The determinant and adjoint norm of the true conformal Jacobian are proved,
then the real-power scalar factors of the actual DJ pushforward are
cancelled. The resulting weight law is exactly gamma_source =
scale^(n-p) gamma_target composed with F, including p=n. No orientation
certificate or scalar gauge relation is assumed. The isometry and actual
background-gradient chain rule remain inputs. Author: Codex AI
Codex AI; reuses the attributed metric, adjoint, matrix and
real-power proofs in ActualMetricGauge and pinned Mathlib.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient

set_option backward.isDefEq.respectTransparency false

theorem abs_det_of_conformal_matrix {n : ℕ} (A : CalderonN.Mat n)
    (scale : ℝ) (hs : 0 < scale) (hA : A * Aᵀ = scale ^ 2 • (1 : CalderonN.Mat n)) :
    |A.det| = scale ^ n := by
  have hd := congrArg Matrix.det hA
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] at hd
  have hsq : |A.det| ^ 2 = (scale ^ n) ^ 2 := by
    calc
      _ = A.det * A.det := by rw [sq_abs,pow_two]
      _ = (scale ^ 2) ^ n := hd
      _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; omega
  nlinarith [abs_nonneg A.det,pow_nonneg hs.le n]

theorem norm_adjoint_of_conformal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (scale : ℝ) (hs : 0 < scale)
    (hD : ∀ v : E, D (D.adjoint v) = scale ^ 2 • v) (a : E) :
    ‖D.adjoint a‖ = scale * ‖a‖ := by
  have hsq : ‖D.adjoint a‖ ^ 2 = scale ^ 2 * ‖a‖ ^ 2 := by
    calc
      _ = ⟪D.adjoint a,D.adjoint a⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪D (D.adjoint a),a⟫_ℝ := D.adjoint_inner_right _ _
      _ = _ := by rw [hD,real_inner_smul_left,real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (D.adjoint a),mul_nonneg hs.le (norm_nonneg a)]

set_option maxHeartbeats 1500000 in
theorem scalar_weight_of_scale_ratio (n : ℕ) (p γs γt d r t scale : ℝ)
    (hs : 0 < scale) (hr : 0 < r) (hγs : 0 < γs)
    (hd : d = scale ^ n) (ht : t = scale * r)
    (hscale : scale ^ 2 = (γt * r ^ (p-2)) / (d⁻¹ * (γs * t ^ (p-2)))) :
    γs = scale ^ ((n : ℝ) - p) * γt := by
  have htpos : 0 < t := by rw [ht]; exact mul_pos hs hr
  have hdpos : 0 < d := by rw [hd]; exact pow_pos hs n
  have hrp : r ^ (p-2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hden : d⁻¹ * (γs * t ^ (p-2)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hdpos.ne') (mul_ne_zero hγs.ne' (Real.rpow_pos_of_pos htpos _).ne')
  have hm := (eq_div_iff hden).mp hscale
  rw [ht,Real.mul_rpow hs.le hr.le] at hm
  have hpowers : scale ^ 2 * scale ^ (p-2) = scale ^ p := by
    rw [← Real.rpow_natCast scale 2,← Real.rpow_add hs]
    congr 1
    norm_num
  have hm' : (scale ^ 2 * d⁻¹ * γs * scale ^ (p-2)) * r ^ (p-2) = γt * r ^ (p-2) := by
    nlinarith [hm]
  have hc := mul_right_cancel₀ hrp hm'
  have he : γs * scale ^ p = γt * scale ^ n := by
    rw [hd] at hc
    have hb : scale ^ n ≠ 0 := pow_ne_zero n hs.ne'
    field_simp [hb] at hc
    nlinarith [hpowers]
  rw [Real.rpow_sub hs,Real.rpow_natCast,div_mul_eq_mul_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos hs p).ne').mpr
  nlinarith [he]

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 1500000 in
theorem linearized_metric_pullback_scalar_gauge (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (γs γt : Space n → ℝ) (asrc atgt : Space n → Space n) (F : Space n → Space n)
    (x : Space n) (hγs : 0 < γs x) (hγt : 0 < γt (F x))
    (hasrc : asrc x ≠ 0) (hatgt : atgt (F x) ≠ 0)
    (hJ : (CalderonN.coordinateJacobian F x).det ≠ 0)
    (hchain : asrc x = (fderiv ℝ F x).adjoint (atgt (F x)))
    (hmetric : linearizedMetric p γs asrc x =
      CalderonN.pullbackMetric (linearizedMetric p γt atgt) F x) :
    ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n) ∧
      γs x = scale ^ ((n : ℝ) - p) * γt (F x) := by
  obtain ⟨hμ,hM⟩ := linearized_metric_pullback_conformal hn p hp γs γt asrc atgt F x
    hγs hγt hasrc hatgt hJ hchain hmetric
  let scale := Real.sqrt (metricGaugeScaleSquared p γs γt asrc atgt F x)
  have hs : 0 < scale := Real.sqrt_pos.mpr hμ
  have hs2 : scale ^ 2 = metricGaugeScaleSquared p γs γt asrc atgt F x := Real.sq_sqrt hμ.le
  have hM' : CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
      scale ^ 2 • (1 : CalderonN.Mat n) := by rwa [hs2]
  have hd := abs_det_of_conformal_matrix (CalderonN.coordinateJacobian F x) scale hs hM'
  let D := fderiv ℝ F x
  have he : D.comp D.adjoint = scale ^ 2 • ContinuousLinearMap.id ℝ (Space n) := by
    apply coordinateMatrix_injective
    simpa only [CalderonN.coordinateMatrix_comp,coordinateMatrix_adjoint,coordinateMatrix_smul,
      CalderonN.coordinateMatrix_id,CalderonN.coordinateJacobian,D] using hM'
  have hD (v : Space n) : D (D.adjoint v) = scale ^ 2 • v := by
    exact congrArg (fun T : Space n →L[ℝ] Space n ↦ T v) he
  have haNorm : ‖asrc x‖ = scale * ‖atgt (F x)‖ := by
    rw [hchain]
    exact norm_adjoint_of_conformal D scale hs hD (atgt (F x))
  refine ⟨scale,hs,hM',?_⟩
  exact scalar_weight_of_scale_ratio n p (γs x) (γt (F x))
    |(CalderonN.coordinateJacobian F x).det| ‖atgt (F x)‖ ‖asrc x‖ scale
    hs (norm_pos_iff.mpr hatgt) hγs hd haNorm hs2

end WeightedCalderon.ConductivityMetric
