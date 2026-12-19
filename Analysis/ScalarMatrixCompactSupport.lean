module
public import ScalarMatrixCompactAdjoint
import Mathlib.Tactic

/-! Actual smoothness and compact support of the literal matrix test operator.
No compactness, continuity or LF operator certificate is introduced.
New assembly: Codex AI; Mathlib/PDEAtlas Apache-2.0 reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem contDiff_scalarMatrixNegativeDivergence
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (scalarMatrixNegativeDivergence a u) := by
  unfold scalarMatrixNegativeDivergence
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  exact (PDE.contDiff_top_partialDeriv
    ((ha i j).mul (PDE.contDiff_top_partialDeriv hu (i := j))) (i := i)).neg

theorem hasCompactSupport_scalarMatrixNegativeDivergence
    (a : Fin n → Fin n → E → ℝ) (phi : E → ℝ) (hc : HasCompactSupport phi) :
    HasCompactSupport (scalarMatrixNegativeDivergence a phi) := by
  have hterm (i j : Fin n) : HasCompactSupport
      (fun x => -PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j phi y) x) := by
    have hcf : HasCompactSupport (fun y => a i j y * PDE.partialDeriv j phi y) :=
      (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_left
    exact (hcf.fderiv_apply ℝ (EuclideanSpace.single i 1)).neg
  have hsum : HasCompactSupport (∑ i : Fin n, ∑ j : Fin n,
      (fun x => -PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j phi y) x)) :=
    HasCompactSupport.finset_sum (fun i _ =>
      HasCompactSupport.finset_sum (fun j _ => hterm i j))
  have he : (∑ i : Fin n, ∑ j : Fin n,
      (fun x => -PDE.partialDeriv i (fun y => a i j y * PDE.partialDeriv j phi y) x)) =
      scalarMatrixNegativeDivergence a phi := by
    funext x
    simp only [Finset.sum_apply]
    rfl
  exact he ▸ hsum

end WeightedCalderon.DistributionRegularity
