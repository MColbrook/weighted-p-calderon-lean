module
public import ScalarMatrixCompactAdjoint
import Mathlib.Tactic

/-! Exact identity-plus-perturbation divergence algebra with the actual
Euclidean Laplacian. Codex AI; PDEAtlas coordinate calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalarMatrixNegativeDivergence_identity
    (u : E → ℝ) (x : E) :
    scalarMatrixNegativeDivergence (fun i j _ => if i=j then (1 : ℝ) else 0) u x=
      -PDE.laplacian u x := by
  have ht (i j : Fin n) :
      -PDE.partialDeriv i (fun y => (if i=j then (1 : ℝ) else 0)*PDE.partialDeriv j u y) x=
      if i=j then -PDE.partialDeriv i (PDE.partialDeriv i u) x else 0 := by
    by_cases h : i=j
    · subst j
      simp only [ite_true,one_mul]
    · simp [h,PDE.partialDeriv]
  unfold scalarMatrixNegativeDivergence
  simp_rw [ht]
  simp [PDE.laplacian,Finset.sum_neg_distrib]

theorem scalarMatrixNegativeDivergence_identity_add
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (x : E) :
    scalarMatrixNegativeDivergence
      (fun i j y => (if i=j then (1 : ℝ) else 0)+a i j y) u x=
      -PDE.laplacian u x+scalarMatrixNegativeDivergence a u x := by
  have ht (i j : Fin n) :
      -PDE.partialDeriv i
        (fun y => ((if i=j then (1 : ℝ) else 0)+a i j y)*PDE.partialDeriv j u y) x=
      (-PDE.partialDeriv i
        (fun y => (if i=j then (1 : ℝ) else 0)*PDE.partialDeriv j u y) x)+
      (-PDE.partialDeriv i (fun y => a i j y*PDE.partialDeriv j u y) x) := by
    have he : (fun y => ((if i=j then (1 : ℝ) else 0)+a i j y)*PDE.partialDeriv j u y)=
        (fun y => (if i=j then (1 : ℝ) else 0)*PDE.partialDeriv j u y+
          a i j y*PDE.partialDeriv j u y) := by funext y;ring
    rw [he,PDE.partialDeriv_add
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : E => if i=j then (1 : ℝ) else 0)).mul
        (PDE.contDiff_top_partialDeriv hu (i := j))).differentiable (by simp)).differentiableAt
      (((ha i j).mul (PDE.contDiff_top_partialDeriv hu (i := j))).differentiable (by simp)).differentiableAt]
    ring
  have he :
      scalarMatrixNegativeDivergence
        (fun i j y => (if i=j then (1 : ℝ) else 0)+a i j y) u x=
      scalarMatrixNegativeDivergence
        (fun i j _ => if i=j then (1 : ℝ) else 0) u x+
      scalarMatrixNegativeDivergence a u x := by
    unfold scalarMatrixNegativeDivergence
    simp_rw [ht]
    simp only [Finset.sum_add_distrib]
  rw [he,scalarMatrixNegativeDivergence_identity]

end WeightedCalderon.DistributionRegularity
