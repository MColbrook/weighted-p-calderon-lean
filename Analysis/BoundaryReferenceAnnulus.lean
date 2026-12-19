module

public import BoundaryNormalProjectionError

/-! The actual nearby-cotangent reference line has a positive physical band.
A real reverse-triangle estimate retains the datum and cotangent-difference
errors. Explicit smallness relative to the genuine center normal length
then gives a positive lower bound throughout a positive scalar level strip.
No annular or ellipticity certificate is assumed. The center normal floor
and actual datum/coefficient budgets are displayed; source finite-chart
realization is a separate obligation.
Codex AI; reuse pinned CLM/norm algebra.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem center_normal_line_le_physical_reference_errors
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M M0 : E→L[ℝ]F) (r w : E) (t : ℝ) :
    |t| *‖M0 w‖≤‖M (r+t • w)‖+‖M‖*‖r‖+
      |t| *(‖M-M0‖*‖w‖) := by
  have heq : t • M0 w=M (r+t • w)-M r-t • (M-M0) w := by
    simp only [map_add,map_smul,ContinuousLinearMap.sub_apply,smul_sub]
    abel
  have hleft : |t| *‖M0 w‖=‖t • M0 w‖ := by rw [norm_smul,Real.norm_eq_abs]
  rw [hleft,heq]
  calc
    _≤‖M (r+t • w)-M r‖+‖t • (M-M0) w‖ := norm_sub_le _ _
    _≤(‖M (r+t • w)‖+‖M r‖)+‖t • (M-M0) w‖ :=
      by linarith only [norm_sub_le (M (r+t • w)) (M r)]
    _≤(‖M (r+t • w)‖+‖M‖*‖r‖)+|t| *(‖M-M0‖*‖w‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      have hMr := M.le_opNorm r
      have hdiff := mul_le_mul_of_nonneg_left ((M-M0).le_opNorm w) (abs_nonneg t)
      linarith only [hMr,hdiff]

theorem physical_reference_line_lower_bound_of_explicit_budgets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M M0 : E→L[ℝ]F) (r w : E)
    (a c Cg D μ δ t : ℝ)
    (ha : 0<a) (hc : 0<c) (hCg : 0<Cg) (hD : 0<D) (hμ : 0<μ)
    (hδ : 0≤δ) (hδsmall : δ≤a*c/2)
    (hnormal : c≤‖M0 w‖) (hM : ‖M‖≤Cg)
    (hr : ‖r‖≤δ*μ/(2*Cg))
    (hdiff : ‖M-M0‖*‖w‖≤δ/(2*D))
    (ht : a*μ≤t) (htD : t≤D*μ) :
    (a*c/2)*μ≤‖M (r+t • w)‖ := by
  have ht0 : 0<t := (mul_pos ha hμ).trans_le ht
  have htAbs : |t|=t := abs_of_pos ht0
  have hMr : ‖M‖*‖r‖≤δ*μ/2 := by
    have hh := mul_le_mul hM hr (norm_nonneg r) hCg.le
    have heq : Cg*(δ*μ/(2*Cg))=δ*μ/2 := by field_simp [hCg.ne']
    exact hh.trans_eq heq
  have herror : |t| *(‖M-M0‖*‖w‖)≤δ*μ/2 := by
    rw [htAbs]
    have hh := mul_le_mul htD hdiff
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hD.le hμ.le)
    have heq : (D*μ)*(δ/(2*D))=δ*μ/2 := by field_simp [hD.ne']
    exact hh.trans_eq heq
  have hnormalTerm : (a*c)*μ≤|t| *‖M0 w‖ := by
    rw [htAbs]
    have hh := mul_le_mul ht hnormal hc.le ht0.le
    nlinarith only [hh]
  have hsum := center_normal_line_le_physical_reference_errors M M0 r w t
  have hsmall := mul_le_mul_of_nonneg_right hδsmall hμ.le
  nlinarith only [hnormalTerm,hsum,hMr,herror,hsmall]

end WeightedCalderon.CriticalRegularity
