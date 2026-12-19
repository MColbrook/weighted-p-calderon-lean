module
public import ActualSmoothDomainPrescribedGradientDomainCoefficients
public import PDE.FDeriv.Operators
import Mathlib.Tactic
/-! Smooth matrix first-coordinate fields have derived SAME-exponent bounds on
the actual (possibly nonconvex) closed domain. A containing compact convex
ball is constructed, and actual Frechet differentiation/evaluation supplies
the classical coordinate derivative; no derivative budget is an input.
Codex AI; Mathlib compact C1 calculus and attributed compact Holder transport. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_matrix_first_coordinate_holder
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (γ : ℝ≥0) (hγ : γ≤1) :
    (∀ k i j,ContDiff ℝ 1 (PDE.partialDeriv k (fun x => g x i j))) ∧
    ∃ C : ℝ≥0,∀ k i j,HolderOnWith C γ
      (PDE.partialDeriv k (fun x => g x i j))
      (closure (D.carrier : Set (Space (m+1)))) := by
  classical
  have hDC (k i j : Fin (m+1)) :
      ContDiff ℝ 1 (PDE.partialDeriv k (fun x => g x i j)) := by
    let B : (Space (m+1)→L[ℝ] ℝ)→L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
    exact B.contDiff.comp
      ((contDiffOn_univ.mp (hg.1 i j)).fderiv_right (m := 1) (by simp))
  obtain ⟨R,hR,hRoom⟩ := D.bounded.isCompact_closure.isBounded.subset_ball_lt
    0 (0 : Space (m+1))
  have hBudget : ∀ k i j,∃ C M : ℝ≥0,
      HolderOnWith C γ (PDE.partialDeriv k (fun x => g x i j))
        (closedBall (0 : Space (m+1)) R) ∧
      ∀ x∈closedBall (0 : Space (m+1)) R,
        ‖PDE.partialDeriv k (fun x => g x i j) x‖≤(M : ℝ) :=
    fun k i j => exists_actual_holder_bound_of_compact_convex_C1
      (closedBall 0 R) (isCompact_closedBall 0 R) (convex_closedBall 0 R)
      _ (hDC k i j).contDiffOn γ hγ
  choose C M hC hM using hBudget
  refine ⟨hDC,∑ k,∑ i,∑ j,C k i j,?_⟩
  intro k i j
  apply ((hC k i j).mono (hRoom.trans ball_subset_closedBall)).mono_const
  apply le_trans (Finset.single_le_sum (f := fun j => C k i j)
    (fun j _ => show 0≤C k i j from zero_le) (Finset.mem_univ j))
  apply le_trans (Finset.single_le_sum (f := fun i => ∑ j,C k i j)
    (fun i _ => show 0≤(∑ j,C k i j : ℝ≥0) from zero_le) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun k => ∑ i,∑ j,C k i j)
    (fun k _ => show 0≤(∑ i,∑ j,C k i j : ℝ≥0) from zero_le) (Finset.mem_univ k)
end WeightedCalderon.CriticalRegularity
