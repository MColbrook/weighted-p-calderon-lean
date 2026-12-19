module
public import FiniteBoxObservationWindow
/-! Actual positive half-box geometry in finite sup-norm coordinates.
Codex AI; Mathlib convex balls, half-spaces and compact
closures reused. The open normal face is literal, not a trace predicate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def positiveHalfBox {n : ℕ} (r : ℝ) : Set (Fin (n+1) → ℝ) :=
  ball 0 r ∩ {x | 0 < x (Fin.last n)}

theorem positiveHalfBox_eq_openCoordinateBox {n : ℕ} {r : ℝ} (hr : 0 < r) :
    positiveHalfBox (n := n) r =
      openCoordinateBox (fun j => if j = Fin.last n then 0 else -r) (fun _ => r) := by
  have hb (x : Fin (n+1) → ℝ) :
      x ∈ ball 0 r ↔ ∀ j, -r < x j ∧ x j < r := by
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
  ext x
  constructor
  · rintro ⟨hx, hpos⟩ j
    have hbounds := (hb x).mp hx j
    by_cases hj : j = Fin.last n
    · subst j
      simpa using And.intro hpos hbounds.2
    · simpa only [if_neg hj] using hbounds
  · intro hx
    refine ⟨(hb x).mpr (fun j => ?_), ?_⟩
    · have hj := hx j
      by_cases hlast : j = Fin.last n
      · subst j
        simp at hj
        exact ⟨by linarith [hj.1], hj.2⟩
      · simpa only [if_neg hlast] using hj
    · change 0 < x (Fin.last n)
      simpa using (hx (Fin.last n)).1

theorem positiveHalfBox_nonempty {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (positiveHalfBox (n := n) r).Nonempty := by
  let q : Fin (n+1) → ℝ := fun j => if j = Fin.last n then r / 2 else 0
  refine ⟨q, ?_, ?_⟩
  · rw [mem_ball, dist_pi_lt_iff hr]
    intro j
    by_cases hj : j = Fin.last n
    · simpa [q, hj, Real.dist_eq, abs_of_pos hr] using half_lt_self hr
    · simpa [q, hj] using hr
  · change 0 < q (Fin.last n)
    simpa [q] using half_pos hr

theorem positiveHalfBox_isOpen {n : ℕ} (r : ℝ) :
    IsOpen (positiveHalfBox (n := n) r) :=
  isOpen_ball.inter (isOpen_Ioi.preimage (continuous_apply (Fin.last n)))

theorem positiveHalfBox_isConnected {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsConnected (positiveHalfBox (n := n) r) := by
  have hconv : Convex ℝ (positiveHalfBox (n := n) r) :=
    (convex_ball (0 : Fin (n+1) → ℝ) r).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage
        ((ContinuousLinearMap.proj (Fin.last n) :
          (Fin (n+1) → ℝ) →L[ℝ] ℝ).toLinearMap))
  exact hconv.isConnected (positiveHalfBox_nonempty hr)

theorem closure_positiveHalfBox_subset_closedBall {n : ℕ} (r : ℝ) :
    closure (positiveHalfBox (n := n) r) ⊆ closedBall 0 r :=
  (closure_mono inter_subset_left).trans closure_ball_subset_closedBall

theorem positiveHalfBox_isCompact_closure {n : ℕ} (r : ℝ) :
    IsCompact (closure (positiveHalfBox (n := n) r)) :=
  (isCompact_closedBall (0 : Fin (n+1) → ℝ) r).of_isClosed_subset
    isClosed_closure (closure_positiveHalfBox_subset_closedBall r)
end WeightedCalderon.ObservationGeometry
