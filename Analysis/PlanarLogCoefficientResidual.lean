module
public import PlanarLogRegularizedJets
import Mathlib.Tactic
/-! Actual expanded divergence residual of the planar logarithmic regularization.
Quadratic coefficient errors and linear derivative errors imply one epsilon-uniform
pointwise bound. The Taylor hypotheses are still explicit in this generic helper;
the final native metric application must derive them from actual normal charts.
PDEAtlas/Mathlib Apache-2.0 calculus is reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open PotentialTheory.Planar
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

def planarRegularizedCoefficientResidual
    (b : Fin 2 → Fin 2 → E → ℝ) (eps : ℝ) (x : E) : ℝ :=
  -(∑ i : Fin 2, ∑ j : Fin 2,
      (PDE.partialDeriv i (b i j) x *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) x +
        b i j x * PDE.partialDeriv i
          (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x))

theorem planar_regularized_coefficient_residual_eq_negative_divergence
    (b : Fin 2 → Fin 2 → E → ℝ) (eps : ℝ) (heps : eps ≠ 0) (x : E)
    (hb : ∀ i j, DifferentiableAt ℝ (b i j) x) :
    planarRegularizedCoefficientResidual b eps x =
      -(∑ i : Fin 2, PDE.partialDeriv i
        (fun y : E => ∑ j : Fin 2, b i j y *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x) := by
  have hf2 : ContDiffAt ℝ 2 (regularizedFundamentalSolution eps) x :=
    ((contDiff_regularizedFundamentalSolution heps).of_le (by simp)).contDiffAt
  have hd (j : Fin 2) : DifferentiableAt ℝ
      (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x :=
    (PDE.contDiffAt_partialDeriv 1 hf2 j).differentiableAt_one
  unfold planarRegularizedCoefficientResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hsum : PDE.partialDeriv i
      (fun y : E => ∑ j : Fin 2, b i j y *
        PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x =
      ∑ j : Fin 2, PDE.partialDeriv i
        (fun y : E => b i j y * PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x := by
    simpa using! (PDE.partialDeriv_sum (n := 2) Finset.univ
      (f := fun j (y : E) => b i j y *
        PDE.partialDeriv j (regularizedFundamentalSolution eps) y)
      (x := x) (fun j _ => (hb i j).mul (hd j)) i)
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  exact (PDE.partialDeriv_mul (hb i j) (hd j)).symm

theorem planar_regularized_coefficient_residual_bound
    (b : Fin 2 → Fin 2 → E → ℝ) (eps : ℝ) (heps : eps ≠ 0) (x : E)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ i j, |b i j x| ≤ C * ‖x‖ ^ 2)
    (hdb : ∀ i j, |PDE.partialDeriv i (b i j) x| ≤ C * ‖x‖) :
    |planarRegularizedCoefficientResidual b eps x| ≤ 16 * C / (2 * Real.pi) := by
  let a : ℝ := 1 / (2 * Real.pi)
  have ht (i j : Fin 2) :
      |PDE.partialDeriv i (b i j) x *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) x +
        b i j x * PDE.partialDeriv i
          (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| ≤ 4 * C * a := by
    calc
      _ ≤ |PDE.partialDeriv i (b i j) x *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) x| +
          |b i j x * PDE.partialDeriv i
            (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| :=
        abs_add_le _ _
      _ = |PDE.partialDeriv i (b i j) x| *
          |PDE.partialDeriv j (regularizedFundamentalSolution eps) x| +
          |b i j x| * |PDE.partialDeriv i
            (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| := by
        rw [abs_mul, abs_mul]
      _ ≤ (C * ‖x‖) * |PDE.partialDeriv j (regularizedFundamentalSolution eps) x| +
          (C * ‖x‖ ^ 2) * |PDE.partialDeriv i
            (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (hdb i j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _))
      _ = C * (‖x‖ * |PDE.partialDeriv j (regularizedFundamentalSolution eps) x|) +
          C * (‖x‖ ^ 2 * |PDE.partialDeriv i
            (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x|) := by ring
      _ ≤ C * a + C * (3 * a) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (planar_regularized_log_weighted_gradient_bound eps heps j x) hC)
          (mul_le_mul_of_nonneg_left
            (planar_regularized_log_weighted_hessian_bound eps heps i j x) hC)
      _ = 4 * C * a := by ring
  unfold planarRegularizedCoefficientResidual
  rw [abs_neg]
  calc
    _ ≤ ∑ i : Fin 2, |∑ j : Fin 2,
        (PDE.partialDeriv i (b i j) x *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) x +
        b i j x * PDE.partialDeriv i
          (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        |PDE.partialDeriv i (b i j) x *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) x +
        b i j x * PDE.partialDeriv i
          (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 4 * C * a :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ht i j))
    _ = 16 * C / (2 * Real.pi) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [a]
      ring

end WeightedCalderon.DistributionRegularity
