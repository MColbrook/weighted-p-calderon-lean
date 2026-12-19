module

public import PDE.FDeriv.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

/-!
# Actual coordinate derivatives of the quadratic concentric-ball level

The squared-radius level is smooth even at the centre. Its true first
and second coordinate derivatives and the bounds2/(s-r),2/(s-r)^2 on the
larger closed ball are proved by actual Frechet calculus and real-field
inequalities. This avoids any differentiability premise for the norm at
zero and supplies a genuinely quantitative second-cutoff construction.
Reuse: Mathlib norm-squared calculus and PDEAtlas coordinate derivatives.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Metric
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def quadraticBallLevel {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (s^2-‖x-z‖^2)/(s^2-r^2)

theorem quadraticBallLevel_contDiff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticBallLevel z r s) := by
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _

theorem quadraticBallLevel_partial {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv i (quadraticBallLevel z r s) x=(-2/(s^2-r^2))*(x i-z i) := by
  have hN := ((hasFDerivAt_id x).sub_const z).norm_sq
  have hd := ((hasFDerivAt_const (s^2) x).sub hN).const_smul ((s^2-r^2)⁻¹)
  change HasFDerivAt (fun y => (s^2-r^2)⁻¹ • (s^2-‖y-z‖^2)) _ x at hd
  have heq : quadraticBallLevel z r s=
      fun y => (s^2-r^2)⁻¹ • (s^2-‖y-z‖^2) := by
    funext y
    simp only [quadraticBallLevel,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [heq,PDE.partialDeriv,hd.fderiv]
  simp [ContinuousLinearMap.comp_apply,smul_eq_mul,div_eq_mul_inv,EuclideanSpace.inner_single_right,conj_trivial]
  <;> ring

theorem quadraticBallLevel_second_partial {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv k (PDE.partialDeriv i (quadraticBallLevel z r s)) x=
      (-2/(s^2-r^2))*(if k=i then 1 else 0) := by
  have heq : PDE.partialDeriv i (quadraticBallLevel z r s)=
      fun y => (-2/(s^2-r^2))*(y i-z i) := funext (quadraticBallLevel_partial z r s i)
  rw [heq]
  change PDE.partialDeriv k (fun y => (-2/(s^2-r^2)) • (y i-z i)) x=_
  have hcoord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt
  rw [PDE.partialDeriv_const_smul,
    PDE.partialDeriv_sub hcoord (differentiableAt_const (z i)),PDE.partialDeriv_coord,PDE.partialDeriv_const]
  simp only [sub_zero,smul_eq_mul]

theorem quadraticBallLevel_partial_bound {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall z s) :
    |PDE.partialDeriv i (quadraticBallLevel z r s) x| ≤ 2/(s-r) := by
  have hgap : 0 < s-r := sub_pos.mpr hrs
  have hden : 0 < s^2-r^2 := by nlinarith
  have hn : ‖x-z‖ ≤ s := mem_closedBall_iff_norm.mp hx
  have hcoord : |x i-z i| ≤ s := by
    simpa only [Real.norm_eq_abs,PiLp.sub_apply] using (PiLp.norm_apply_le (x-z) i).trans hn
  rw [quadraticBallLevel_partial,abs_mul,abs_div,abs_of_pos hden]
  norm_num only [abs_neg]
  calc
    (2/(s^2-r^2))*|x i-z i| ≤ (2/(s^2-r^2))*s :=
      mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ ≤ 2/(s-r) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hden hgap).mpr
      nlinarith [mul_nonneg hr.le hgap.le]

theorem quadraticBallLevel_second_partial_bound {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (i k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |PDE.partialDeriv k (PDE.partialDeriv i (quadraticBallLevel z r s)) x| ≤ 2/(s-r)^2 := by
  have hgap : 0 < s-r := sub_pos.mpr hrs
  have hden : 0 < s^2-r^2 := by nlinarith
  have hgap2 : (s-r)^2 ≤ s^2-r^2 := by nlinarith [mul_nonneg hr.le hgap.le]
  rw [quadraticBallLevel_second_partial,abs_mul,abs_div,abs_of_pos hden]
  norm_num only [abs_neg]
  have hdelta : |(if k=i then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  calc
    (2/(s^2-r^2))*|(if k=i then (1 : ℝ) else 0)| ≤ (2/(s^2-r^2))*1 :=
      mul_le_mul_of_nonneg_left hdelta (by positivity)
    _ ≤ 2/(s-r)^2 := by
      rw [mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hgap) hgap2


end WeightedCalderon.CriticalRegularity
