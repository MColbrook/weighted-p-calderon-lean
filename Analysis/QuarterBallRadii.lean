module

public import FiniteAmplitudeAlternative

/-!
# Exact quarter-radius geometry for true nested-ball gradient graphs

The successor radius is defined by two actual halvings, matching the
half-ball output of the PDE alternative applied at half the outer radius.
This preserves the dependent domains without an assumed transport
certificate. Positivity, monotonicity and the literal geometric formula
are proved by real arithmetic and induction. Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric

set_option autoImplicit false

def quarterRadius (R : ℝ) : ℕ → ℝ
  | 0 => R
  | j+1 => (quarterRadius R j/2)/2

theorem quarterRadius_zero (R : ℝ) : quarterRadius R 0=R := rfl

theorem quarterRadius_succ (R : ℝ) (j : ℕ) :
    quarterRadius R (j+1)=(quarterRadius R j/2)/2 := rfl

theorem quarterRadius_eq_pow (R : ℝ) (j : ℕ) : quarterRadius R j=(1/4 : ℝ)^j*R := by
  induction j with
  | zero => simp [quarterRadius]
  | succ j ih => rw [quarterRadius_succ,ih,pow_succ]; ring

theorem quarterRadius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) : 0 < quarterRadius R j := by
  rw [quarterRadius_eq_pow]
  positivity

theorem quarterRadius_antitone {R : ℝ} (hR : 0 ≤ R) : Antitone (quarterRadius R) := by
  apply antitone_nat_of_succ_le
  intro j
  have hj : 0 ≤ quarterRadius R j := by rw [quarterRadius_eq_pow]; positivity
  rw [quarterRadius_succ]
  linarith

theorem quarterRadius_le {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : quarterRadius R j ≤ R :=
  ((quarterRadius_antitone hR) (Nat.zero_le j)).trans_eq (quarterRadius_zero R)

theorem quarterBall_closure_subset_initial {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    closure (ball z (quarterRadius R j)) ⊆ closedBall z R := by
  apply isClosed_closedBall.closure_subset_iff.mpr
  exact ball_subset_closedBall.trans (closedBall_subset_closedBall (quarterRadius_le hR j))


end WeightedCalderon.CriticalRegularity
