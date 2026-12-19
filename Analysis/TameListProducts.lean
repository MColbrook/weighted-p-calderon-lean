module

public import TameSmoothDerivativeProducts
public import FactorWordDifferentiation
public import PDE.Analysis.MeasureTheory.LpNorm

/-!
# Tame bounds for the actual finite lists in a chain expansion

This transfers the support-independent scalar product estimate to
labelled derivative lists. The constant depends on dimension, Sobolev
order and list length; it does not depend on labels, functions or words.
The estimate asserts actual L2 membership as well as a real norm bound.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ} [NeZero n] {ι : Type*}

theorem derivativeFactorProduct_eq_prod_get
    (u : ι → ℝ^n → ℝ) (fs : List (DerivativeFactor n ι)) (x : ℝ^n) :
    derivativeFactorProduct u fs x =
      ∏ i : Fin fs.length,
        PDE.iteratedPartialDeriv (fs.get i).2 (u (fs.get i).1) x := by
  induction fs with
  | nil => simp [derivativeFactorProduct]
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    change PDE.iteratedPartialDeriv w (u j) x * derivativeFactorProduct u fs x =
      PDE.iteratedPartialDeriv w (u j) x *
        ∏ i : Fin fs.length, PDE.iteratedPartialDeriv (fs.get i).2 (u (fs.get i).1) x
    exact congrArg (fun a => PDE.iteratedPartialDeriv w (u j) x * a) ih

theorem factorDerivativeOrder_eq_sum_get (fs : List (DerivativeFactor n ι)) :
    factorDerivativeOrder fs = ∑ i : Fin fs.length, (fs.get i).2.length := by
  induction fs with
  | nil => simp [factorDerivativeOrder]
  | cons f fs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    change f.2.length + factorDerivativeOrder fs =
      f.2.length + ∑ i : Fin fs.length, (fs.get i).2.length
    exact congrArg (fun a => f.2.length + a) ih

def derivativeFactorTameBudget (m : ℕ) (u : ι → ℝ^n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    (fs : List (DerivativeFactor n ι)) : ℝ :=
  smoothTameProductBudget m (fun i : Fin fs.length => u (fs.get i).1)
    (fun i => hu _) (fun i => hc _)

theorem derivativeFactorTameBudget_nonneg (m : ℕ) (u : ι → ℝ^n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    (fs : List (DerivativeFactor n ι)) :
    0 ≤ derivativeFactorTameBudget m u hu hc fs := by
  unfold derivativeFactorTameBudget smoothTameProductBudget
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun j _ => lpNorm_nonneg))

theorem exists_tame_derivative_list_bound (m q : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → ℝ^n → ℝ)
      (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
      (fs : List (DerivativeFactor n ι)), fs.length = q →
      factorDerivativeOrder fs ≤ m →
      MemLp (derivativeFactorProduct u fs) 2 volume ∧
        lpNorm (derivativeFactorProduct u fs) 2 volume ≤
          C * derivativeFactorTameBudget m u hu hc fs := by
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨C,hC,hbound⟩ := exists_tame_smooth_derivative_product_bound (n := n) (q := q) m
  refine ⟨C,hC,fun u hu hc fs hlen horder => ?_⟩
  subst q
  have heq : derivativeFactorProduct u fs =
      (fun x => ∏ i : Fin fs.length,
        PDE.iteratedPartialDeriv (fs.get i).2 (u (fs.get i).1) x) :=
    funext (derivativeFactorProduct_eq_prod_get u fs)
  rw [heq]
  exact hbound (fun i => u (fs.get i).1) (fun i => hu _) (fun i => hc _)
    (fun i => (fs.get i).2) (by rwa [← factorDerivativeOrder_eq_sum_get])

theorem coefficient_times_derivative_list_bound
    (a : ℝ^n → ℝ) (ha : AEStronglyMeasurable a volume)
    (A : ℝ) (hA : 0 ≤ A) (haA : ∀ x, |a x| ≤ A)
    (u : ι → ℝ^n → ℝ) (fs : List (DerivativeFactor n ι))
    (hm : MemLp (derivativeFactorProduct u fs) 2 volume) :
    MemLp (fun x => a x * derivativeFactorProduct u fs x) 2 volume ∧
      lpNorm (fun x => a x * derivativeFactorProduct u fs x) 2 volume ≤
        A * lpNorm (derivativeFactorProduct u fs) 2 volume := by
  have ham : MemLp a ∞ volume :=
    memLp_top_of_bound ha A (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using haA))
  refine ⟨ham.mul hm, (lpNorm_mul_le (s := 2) ham hm).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have hpoint : ∀ x : ℝ^n, ‖a x‖ ≤ A := by
    intro x
    simpa only [Real.norm_eq_abs] using haA x
  have he := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := a) (C := A)
    (Filter.Eventually.of_forall hpoint)
  rw [← toReal_eLpNorm, eLpNorm_exponent_top ha]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal hA)

end

end WeightedCalderon.Nonlinear
