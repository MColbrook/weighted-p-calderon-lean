module
public import PlanarLogCoefficientResidual
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarDistribution
import Mathlib.Tactic

/-! Literal variable-matrix forcing of the smooth planar regularization.
The identity is an ordinary finite-coordinate divergence calculation, with the
exact positive approximate delta and the previously proved actual residual.
No point-source distribution law or limiting Green estimate is assumed.
New assembly: Codex AI; PDEAtlas/Mathlib Apache-2.0 reuse. -/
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

theorem planar_regularized_matrix_forcing
    (b : Fin 2 → Fin 2 → E → ℝ) (eps : ℝ) (heps : eps ≠ 0) (x : E)
    (hb : ∀ i j, DifferentiableAt ℝ (b i j) x) :
    -(∑ i : Fin 2, PDE.partialDeriv i
      (fun y : E => ∑ j : Fin 2,
        ((if i = j then 1 else 0) + b i j y) *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x) =
      poleApproximation eps x + planarRegularizedCoefficientResidual b eps x := by
  have hf2 : ContDiffAt ℝ 2 (regularizedFundamentalSolution eps) x :=
    ((contDiff_regularizedFundamentalSolution heps).of_le (by simp)).contDiffAt
  have hd (j : Fin 2) : DifferentiableAt ℝ
      (PDE.partialDeriv j (regularizedFundamentalSolution eps)) x :=
    (PDE.contDiffAt_partialDeriv 1 hf2 j).differentiableAt_one
  have hrow (i : Fin 2) :
      (fun y : E => ∑ j : Fin 2,
        ((if i = j then 1 else 0) + b i j y) *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) y) =
      (fun y : E => PDE.partialDeriv i (regularizedFundamentalSolution eps) y +
        ∑ j : Fin 2, b i j y * PDE.partialDeriv j (regularizedFundamentalSolution eps) y) := by
    funext y
    simp only [add_mul,Finset.sum_add_distrib]
    simp
  have hsum (i : Fin 2) : DifferentiableAt ℝ
      (fun y : E => ∑ j : Fin 2, b i j y *
        PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x :=
    DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => (hb i j).mul (hd j))
  have hrowderiv (i : Fin 2) : PDE.partialDeriv i
      (fun y : E => ∑ j : Fin 2,
        ((if i = j then 1 else 0) + b i j y) *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x =
      PDE.partialDeriv i (PDE.partialDeriv i (regularizedFundamentalSolution eps)) x +
        PDE.partialDeriv i (fun y : E => ∑ j : Fin 2, b i j y *
          PDE.partialDeriv j (regularizedFundamentalSolution eps) y) x := by
    rw [hrow]
    exact PDE.partialDeriv_add (hd i) (hsum i)
  simp_rw [hrowderiv]
  rw [Finset.sum_add_distrib,neg_add,
    ← PDE.laplacian,laplacian_regularizedFundamentalSolution heps,neg_neg,
    ← planar_regularized_coefficient_residual_eq_negative_divergence b eps heps x hb]

end WeightedCalderon.DistributionRegularity
