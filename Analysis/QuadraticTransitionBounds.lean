module

public import QuadraticTransitionCutoff

/-!
# Actual first and second cutoff bounds with the exact gap powers

The true coordinate chain formulas and actual compact transition budgets
give2*B1/(s-r) and(2*B1+4*B2)/(s-r)^2. Outside the actual cutoff support,
both genuine coordinate derivatives vanish. No dimension-dependent norm
replacement or unsupported derivative formula is used.
Assembly: Codex AI, reusing pinned real-field and
support calculus explicitly proved in the imported modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Metric
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem quadraticTransitionCutoff_partial_bound {n : ℕ}
    (B1 : ℝ) (hB1 : 0 ≤ B1) (hF : ∀ t : ℝ,|deriv Real.smoothTransition t| ≤ B1)
    (z : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |PDE.partialDeriv i (quadraticTransitionCutoff z r s) x| ≤ 2*B1/(s-r) := by
  have hgap : 0 < s-r := sub_pos.mpr hrs
  by_cases hx : x ∈ closedBall z s
  · rw [quadraticTransitionCutoff_partial,abs_mul]
    calc
      _ ≤ (2/(s-r))*B1 := mul_le_mul
        (quadraticBallLevel_partial_bound z hr hrs i x hx) (hF _) (abs_nonneg _) (by positivity)
      _ = 2*B1/(s-r) := by ring
  · have hnot : x ∉ tsupport (quadraticTransitionCutoff z r s) :=
      fun h => hx (quadraticTransitionCutoff_tsupport z hr hrs h)
    rw [PDE.partialDeriv_eq_zero_of_notMem_tsupport i hnot,abs_zero]
    positivity

theorem quadraticTransitionCutoff_second_partial_bound {n : ℕ}
    (B1 B2 : ℝ) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hF : ∀ t : ℝ,|deriv Real.smoothTransition t| ≤ B1 ∧ |deriv (deriv Real.smoothTransition) t| ≤ B2)
    (z : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |PDE.partialDeriv k (PDE.partialDeriv i (quadraticTransitionCutoff z r s)) x| ≤
      (2*B1+4*B2)/(s-r)^2 := by
  have hgap : 0 < s-r := sub_pos.mpr hrs
  by_cases hx : x ∈ closedBall z s
  · rw [quadraticTransitionCutoff_second_partial]
    calc
      _ ≤ |PDE.partialDeriv k (PDE.partialDeriv i (quadraticBallLevel z r s)) x*
          deriv Real.smoothTransition (quadraticBallLevel z r s x)|+
        |PDE.partialDeriv i (quadraticBallLevel z r s) x*
          (PDE.partialDeriv k (quadraticBallLevel z r s) x*
            deriv (deriv Real.smoothTransition) (quadraticBallLevel z r s x))| := abs_add_le _ _
      _ ≤ (2/(s-r)^2)*B1+(2/(s-r))*((2/(s-r))*B2) := by
        rw [abs_mul,abs_mul,abs_mul]
        apply add_le_add
        · exact mul_le_mul (quadraticBallLevel_second_partial_bound z hr hrs i k x)
            (hF _).1 (abs_nonneg _) (by positivity)
        · exact mul_le_mul (quadraticBallLevel_partial_bound z hr hrs i x hx)
            (mul_le_mul (quadraticBallLevel_partial_bound z hr hrs k x hx)
              (hF _).2 (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = (2*B1+4*B2)/(s-r)^2 := by field_simp [hgap.ne']; ring
  · have hnot : x ∉ tsupport (quadraticTransitionCutoff z r s) :=
      fun h => hx (quadraticTransitionCutoff_tsupport z hr hrs h)
    have hnotD : x ∉ tsupport (PDE.partialDeriv i (quadraticTransitionCutoff z r s)) :=
      fun h => hnot (PDE.tsupport_partialDeriv_subset i h)
    rw [PDE.partialDeriv_eq_zero_of_notMem_tsupport k hnotD,abs_zero]
    positivity


end WeightedCalderon.CriticalRegularity
