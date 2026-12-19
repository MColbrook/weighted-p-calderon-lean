module
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarGradient
public import PDE.FDeriv.Euclidean.NormSq
public import PDE.FDeriv.Calculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! Ordinary coordinate jets of the ACTUAL planar logarithmic regularization.
The inverse-radius factors are controlled uniformly in every nonzero epsilon.
PDEAtlas Apache-2.0 formulas and Mathlib Apache-2.0 calculus are reused.
These are flat-kernel estimates, not a variable-metric Green remainder bound.
New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open PotentialTheory.Planar
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planar_regularized_log_hessian
    (eps : ℝ) (heps : eps ≠ 0) (i j : Fin 2) (x : E) :
    PDE.partialDeriv i (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x =
      -(1 / (2 * Real.pi)) *
        ((if i = j then 1 else 0) * (‖x‖ ^ 2 + eps ^ 2) - 2 * x i * x j) /
          (‖x‖ ^ 2 + eps ^ 2) ^ 2 := by
  let c : ℝ := -(1 / (2 * Real.pi))
  have harg (y : E) : 0 < ‖y‖ ^ 2 + eps ^ 2 := by positivity
  have hfirst : PDE.partialDeriv j (regularizedFundamentalSolution eps) =
      fun y : E => c * y j / (‖y‖ ^ 2 + eps ^ 2) := by
    funext y
    exact partialDeriv_regularizedFundamentalSolution eps j y (harg y).ne'
  rw [hfirst]
  have hnum : DifferentiableAt ℝ (fun y : E => c * y j) x := by
    simpa [EuclideanSpace.proj] using!
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).differentiableAt.const_mul c
  have hsq : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
  have hden : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2 + eps ^ 2) x :=
    hsq.add (differentiableAt_const (eps ^ 2))
  rw [PDE.partialDeriv_div i _ _ x hnum hden (harg x).ne']
  have hn : PDE.partialDeriv i (fun y : E => c * y j) x =
      c * (if i = j then 1 else 0) := by
    simpa only [smul_eq_mul, PDE.partialDeriv_coord] using!
      (PDE.partialDeriv_const_smul (n := 2) (c := c)
        (i := i) (f := fun y : E => y j) (x := x))
  have hd : PDE.partialDeriv i (fun y : E => ‖y‖ ^ 2 + eps ^ 2) x = 2 * x i := by
    rw [PDE.partialDeriv_add hsq (differentiableAt_const (eps ^ 2))]
    simp only [EuclideanLaplacian.partialDeriv_norm_sq, PDE.partialDeriv_const, add_zero]
  rw [hn, hd]
  dsimp only [c]
  ring

theorem planar_regularized_log_gradient_bound
    (eps : ℝ) (heps : eps ≠ 0) (i : Fin 2) (x : E) :
    |PDE.partialDeriv i (regularizedFundamentalSolution eps) x| ≤
      (1 / (2 * Real.pi)) * ‖x‖ / (‖x‖ ^ 2 + eps ^ 2) := by
  have harg : 0 < ‖x‖ ^ 2 + eps ^ 2 := by positivity
  have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hcoord : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  rw [partialDeriv_regularizedFundamentalSolution eps i x harg.ne',
    abs_div, abs_mul, abs_neg, abs_of_nonneg hc, abs_of_pos harg]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord hc) harg.le

theorem planar_regularized_log_hessian_bound
    (eps : ℝ) (heps : eps ≠ 0) (i j : Fin 2) (x : E) :
    |PDE.partialDeriv i (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| ≤
      (3 * (1 / (2 * Real.pi))) / (‖x‖ ^ 2 + eps ^ 2) := by
  let S : ℝ := ‖x‖ ^ 2 + eps ^ 2
  let a : ℝ := 1 / (2 * Real.pi)
  have hS : 0 < S := by dsimp [S]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hi : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hprod : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
    simpa only [pow_two] using mul_le_mul hi hj (abs_nonneg (x j)) (norm_nonneg x)
  have hdelta : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by
    split_ifs <;> norm_num
  have hbracket : |(if i = j then 1 else 0 : ℝ) * S - 2 * x i * x j| ≤ 3 * S := by
    calc
      _ ≤ |(if i = j then 1 else 0 : ℝ) * S| + |2 * x i * x j| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le ((if i = j then 1 else 0 : ℝ) * S) (-(2 * x i * x j)))
      _ = |(if i = j then 1 else 0 : ℝ)| * S + 2 * (|x i| * |x j|) := by
        simp only [abs_mul, abs_of_pos hS, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ 1 * S + 2 * ‖x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hdelta hS.le)
          (mul_le_mul_of_nonneg_left hprod (by norm_num))
      _ ≤ 3 * S := by dsimp only [S]; nlinarith [sq_nonneg eps]
  rw [planar_regularized_log_hessian eps heps i j x]
  change |(-a) * ((if i = j then 1 else 0) * S - 2 * x i * x j) / S ^ 2| ≤ 3 * a / S
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg S)]
  apply (div_le_iff₀ (sq_pos_of_pos hS)).mpr
  calc
    a * |(if i = j then 1 else 0) * S - 2 * x i * x j| ≤ a * (3 * S) :=
      mul_le_mul_of_nonneg_left hbracket ha
    _ = (3 * a / S) * S ^ 2 := by field_simp [hS.ne'] <;> ring

theorem planar_regularized_log_weighted_gradient_bound
    (eps : ℝ) (heps : eps ≠ 0) (i : Fin 2) (x : E) :
    ‖x‖ * |PDE.partialDeriv i (regularizedFundamentalSolution eps) x| ≤
      1 / (2 * Real.pi) := by
  have hS : 0 < ‖x‖ ^ 2 + eps ^ 2 := by positivity
  have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hr : ‖x‖ ^ 2 / (‖x‖ ^ 2 + eps ^ 2) ≤ 1 :=
    (div_le_one hS).mpr (by linarith [sq_nonneg eps])
  calc
    _ ≤ ‖x‖ * ((1 / (2 * Real.pi)) * ‖x‖ / (‖x‖ ^ 2 + eps ^ 2)) :=
      mul_le_mul_of_nonneg_left (planar_regularized_log_gradient_bound eps heps i x) (norm_nonneg x)
    _ = (1 / (2 * Real.pi)) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + eps ^ 2)) := by ring
    _ ≤ (1 / (2 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left hr hc
    _ = _ := mul_one _

theorem planar_regularized_log_weighted_hessian_bound
    (eps : ℝ) (heps : eps ≠ 0) (i j : Fin 2) (x : E) :
    ‖x‖ ^ 2 * |PDE.partialDeriv i (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| ≤
      3 * (1 / (2 * Real.pi)) := by
  have hS : 0 < ‖x‖ ^ 2 + eps ^ 2 := by positivity
  have hc : 0 ≤ 3 * (1 / (2 * Real.pi)) := by positivity
  have hr : ‖x‖ ^ 2 / (‖x‖ ^ 2 + eps ^ 2) ≤ 1 :=
    (div_le_one hS).mpr (by linarith [sq_nonneg eps])
  calc
    _ ≤ ‖x‖ ^ 2 * ((3 * (1 / (2 * Real.pi))) / (‖x‖ ^ 2 + eps ^ 2)) :=
      mul_le_mul_of_nonneg_left (planar_regularized_log_hessian_bound eps heps i j x) (sq_nonneg ‖x‖)
    _ = (3 * (1 / (2 * Real.pi))) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + eps ^ 2)) := by ring
    _ ≤ (3 * (1 / (2 * Real.pi))) * 1 := mul_le_mul_of_nonneg_left hr hc
    _ = _ := mul_one _

end WeightedCalderon.DistributionRegularity
