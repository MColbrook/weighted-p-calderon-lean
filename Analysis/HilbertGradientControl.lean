module

public import SingularH10Minimum
public import PDE.Spaces.Sobolev.GraphSpace.Norms
public import PDE.Spaces.Sobolev.Inequalities.Poincare.BoundedDomain

/-! Actual unweighted H1-zero-trace gradient control on the bounded source
domain, derived from the attributed PDEAtlas Poincare theorem and the actual
finite-coordinate gradient norm. This is the norm estimate used to identify
the noncritical weighted form with the usual uniformly elliptic form. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ}

theorem exists_H10_norm_le_gradient (D : SmoothBoundedDomain (m + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : H¹₀((D.carrier : Set (Space (m + 1)))),
      ‖U‖ ≤ C * ‖wkpGradientCLM U.val‖ := by
  obtain ⟨K, hK⟩ := exists_poincare_H10 (Nat.succ_pos m) D.bounded
  refine ⟨((K : ℝ) + 1) * (m + 1), mul_pos (by positivity) (by positivity), ?_⟩
  intro U
  have hrow (i : Fin (m + 1)) : ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖ ≤
      ‖wkpGradientCLM U.val‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [wkpGradientCLM_apply_ae U.val] with x hx
    exact (congrArg norm (hx i)).symm.le.trans (PiLp.norm_apply_le (wkpGradientCLM U.val x) i)
  have hsum : (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) ≤
      (m + 1) * ‖wkpGradientCLM U.val‖ := by
    calc
      _ ≤ ∑ _i : Fin (m + 1), ‖wkpGradientCLM U.val‖ := Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by simp
  have hbase : ‖wkpCoordinateCLM (baseIndex (m + 1) 1) U.val‖ ≤
      (K : ℝ) * (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) := hK U
  have hfull : ‖U‖ ≤ ‖wkpCoordinateCLM (baseIndex (m + 1) 1) U.val‖ +
      (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) :=
    ambient_norm_le_base_add_sum_deriv (U.val : WkpAmbientOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1))))
  calc
    _ ≤ ‖wkpCoordinateCLM (baseIndex (m + 1) 1) U.val‖ +
        (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) := hfull
    _ ≤ (K : ℝ) * (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) +
        (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) := add_le_add hbase le_rfl
    _ = ((K : ℝ) + 1) * (∑ i : Fin (m + 1), ‖wkpCoordinateCLM (singleDerivIndex (m + 1) i) U.val‖) := by ring
    _ ≤ ((K : ℝ) + 1) * ((m + 1) * ‖wkpGradientCLM U.val‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
end WeightedCalderon.WeakProblem
