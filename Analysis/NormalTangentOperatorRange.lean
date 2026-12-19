module
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

/-! A single normal range combines with the independently derived tangent-affine
approximation to give a full operator range. The normal slopes in the tangent
approximation may vary pointwise; the output uses the ONE fixed normal slope.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem norm_operator_sub_projected_affine_of_normal_and_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A F F0 : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ν : E →L[ℝ] ℝ)
    (e : E) (heP : P e = 0) (heν : ν e = 1)
    (d d0 T N Q : ℝ) (hT : 0 ≤ T) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (hApprox : ‖A-(F.comp P+d • ν)‖ ≤ T)
    (hNormal : |A e-d0| ≤ N)
    (hDatum : ‖F-F0‖ ≤ Q) :
    ‖A-(F0.comp P+d0 • ν)‖ ≤
      T+Q*‖P‖+(T*‖e‖+N)*‖ν‖ := by
  have heval : (A-(F.comp P+d • ν)) e = A e-d := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,heP,map_zero,ContinuousLinearMap.smul_apply,
      smul_eq_mul,heν,mul_one,zero_add]
  have hDiff : |A e-d| ≤ T*‖e‖ := by
    rw [←Real.norm_eq_abs,←heval]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hApprox (norm_nonneg _))
  have hd : |d-d0| ≤ T*‖e‖+N := by
    calc
      |d-d0| = |(A e-d0)-(A e-d)| := by congr 1 <;> ring
      _ ≤ |A e-d0|+|A e-d| := abs_sub _ _
      _ ≤ N+T*‖e‖ := add_le_add hNormal hDiff
      _ = _ := by ring
  have hcomp : ‖(F-F0).comp P‖ ≤ Q*‖P‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hDatum (norm_nonneg _))
  have hsmul : ‖(d-d0) • ν‖ ≤ (T*‖e‖+N)*‖ν‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have hEq : A-(F0.comp P+d0 • ν) =
      (A-(F.comp P+d • ν))+((F-F0).comp P+(d-d0) • ν) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hEq]
  exact (norm_add_le _ _).trans
    ((add_le_add hApprox ((norm_add_le _ _).trans (add_le_add hcomp hsmul))).trans_eq
      (by ring))

end WeightedCalderon.CriticalRegularity
