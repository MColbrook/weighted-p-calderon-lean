module
public import ScalarCoefficientCompactIBP
public import PlanarLogRegularizedForcing
import Mathlib.Tactic

/-! Genuine compact-test formal adjointness for every smooth scalar matrix
divergence, including exact finite-sum integrability. The right operator uses the
transpose matrix; symmetry is not assumed silently. New assembly:
Codex AI; PDEAtlas/Mathlib Apache-2.0 calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def scalarMatrixNegativeDivergence (a : Fin n → Fin n → E → ℝ)
    (u : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (-PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j u y) x)

theorem scalarMatrixNegativeDivergence_eq_negative_row_divergence
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (x : E) :
    scalarMatrixNegativeDivergence a u x =
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun y => ∑ j : Fin n, a i j y * PDE.partialDeriv j u y) x) := by
  have hrow (i : Fin n) : PDE.partialDeriv i
      (fun y => ∑ j : Fin n,a i j y * PDE.partialDeriv j u y) x =
      ∑ j : Fin n,PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j u y) x := by
    exact PDE.partialDeriv_sum Finset.univ
      (fun j _ => (((ha i j).mul (PDE.contDiff_top_partialDeriv hu (i := j))).differentiable (by simp)).differentiableAt) i
  simp only [scalarMatrixNegativeDivergence,hrow,Finset.sum_neg_distrib]

theorem scalarMatrixNegativeDivergence_compact_adjoint
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (u phi : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    (∫ x,u x * scalarMatrixNegativeDivergence a phi x) =
      ∫ x,phi x * scalarMatrixNegativeDivergence (fun i j => a j i) u x := by
  have hL (i j : Fin n) : Integrable (fun x => u x *
      (-PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j phi y) x)) := by
    have hflux := (ha i j).mul (PDE.contDiff_top_partialDeriv hphi (i := j))
    have hcf : HasCompactSupport (fun x => a i j x * PDE.partialDeriv j phi x) :=
      (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_left
    have hcd : HasCompactSupport
        (fun x => -PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j phi y) x) :=
      (hcf.fderiv_apply ℝ (EuclideanSpace.single i 1)).neg
    exact (hu.continuous.mul (PDE.contDiff_top_partialDeriv hflux (i := i)).continuous.neg).integrable_of_hasCompactSupport hcd.mul_left
  have hR (i j : Fin n) : Integrable (fun x => phi x *
      (-PDE.partialDeriv j (fun y => a i j y * PDE.partialDeriv i u y) x)) := by
    have hflux := (ha i j).mul (PDE.contDiff_top_partialDeriv hu (i := i))
    exact (hphi.continuous.mul (PDE.contDiff_top_partialDeriv hflux (i := j)).continuous.neg).integrable_of_hasCompactSupport hc.mul_right
  have htranspose (x : E) : scalarMatrixNegativeDivergence (fun i j => a j i) u x =
      ∑ i : Fin n, ∑ j : Fin n,
        (-PDE.partialDeriv j (fun y => a i j y * PDE.partialDeriv i u y) x) := by
    exact Finset.sum_comm
  simp_rw [htranspose]
  simp only [scalarMatrixNegativeDivergence,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hL i j)),
    integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hR i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum Finset.univ (fun j _ => hL i j),
    integral_finsetSum Finset.univ (fun j _ => hR i j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact scalar_coefficient_compact_second_IBP (a i j) u phi (ha i j) hu hphi hc i j

theorem scalarMatrixNegativeDivergence_compact_selfAdjoint
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x = a j i x)
    (u phi : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    (∫ x,u x * scalarMatrixNegativeDivergence a phi x) =
      ∫ x,phi x * scalarMatrixNegativeDivergence a u x := by
  have he : (fun i j => a j i) = a := by
    funext i j x
    exact (hs i j x).symm
  simpa only [he] using scalarMatrixNegativeDivergence_compact_adjoint a ha u phi hu hphi hc

end WeightedCalderon.DistributionRegularity
