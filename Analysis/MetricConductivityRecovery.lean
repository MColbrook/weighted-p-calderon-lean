module
public import ConductivityMetricSmooth
/-! Genuine recovery of a positive definite metric from its density
times inverse in dimension greater than two. The inverse map is the
actual conductivityMetric, proved by determinant/log algebra.
No conformal normalization or injectivity certificate is supplied.
Codex AI; attributed conductivity algebra and
Mathlib real logarithm / nonsingular inverse proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open Matrix CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem conductivityMetric_density_inverse (hn : 2<n)
    (M : CalderonN.Mat n) (hM : M.PosDef) :
    conductivityMetric (Real.sqrt M.det • M⁻¹)=M := by
  let ρ : ℝ:=Real.sqrt M.det
  have hρ : 0<ρ:=Real.sqrt_pos.mpr hM.det_pos
  have hρdet : ρ^2=M.det:=Real.sq_sqrt hM.det_pos.le
  let A : CalderonN.Mat n:=ρ • M⁻¹
  have hA : A.PosDef:=hM.inv.smul hρ
  have hdet : A.det=ρ^n*(ρ^2)⁻¹ := by
    dsimp only [A]
    rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv',hρdet]
  have hnR : (2 : ℝ)<(n : ℝ):=by exact_mod_cast hn
  have hden : (n : ℝ)-2≠0:=(sub_pos.mpr hnR).ne'
  have hlog : Real.log A.det/((n : ℝ)-2)=Real.log ρ := by
    rw [hdet,Real.log_mul (pow_ne_zero n hρ.ne')
      (inv_ne_zero (pow_ne_zero 2 hρ.ne')),Real.log_inv,Real.log_pow,Real.log_pow]
    field_simp [hden]
    <;> ring
  have hs : conductivityScale A=ρ := by
    rw [conductivityScale_eq_exp A hA,hlog,Real.exp_log hρ]
  have hi : A⁻¹=ρ⁻¹ • M := by
    have hh : (ρ • M⁻¹)⁻¹=ρ⁻¹ • M⁻¹⁻¹:=
      Matrix.inv_smul' _ (Units.mk0 ρ hρ.ne') (isUnit_iff_ne_zero.mpr hM.inv.det_pos.ne')
    dsimp only [A]
    rw [hh,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
  change conductivityMetric A=M
  rw [conductivityMetric,hs,hi,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]

theorem density_inverse_injective_posDef (hn : 2<n)
    (M1 M2 : CalderonN.Mat n) (hM1 : M1.PosDef) (hM2 : M2.PosDef)
    (h : Real.sqrt M1.det • M1⁻¹=Real.sqrt M2.det • M2⁻¹) : M1=M2 :=
  (conductivityMetric_density_inverse hn M1 hM1).symm.trans
    ((congrArg conductivityMetric h).trans (conductivityMetric_density_inverse hn M2 hM2))

theorem metric_eq_of_divergenceCoeff_eq_at (hn : 2<n)
    (g1 g2 : MetricField n) (x : X n)
    (h1 : (g1 x).PosDef) (h2 : (g2 x).PosDef)
    (h : ∀ i j,divergenceCoeff g1 x i j=divergenceCoeff g2 x i j) :
    g1 x=g2 x := by
  apply density_inverse_injective_posDef hn (g1 x) (g2 x) h1 h2
  ext i j
  simpa only [divergenceCoeff,chartVolume,Matrix.smul_apply,smul_eq_mul] using h i j

end WeightedCalderon.ConductivityMetric
