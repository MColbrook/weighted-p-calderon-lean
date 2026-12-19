module
public import ClosedUpperHalfBallGeometry
public import ClosedHalfspaceScalarJet

/-! An actual continuous limiting jet has the same norm bound on the closed
half-ball as its actual interior values. Real upper closure geometry and
Mathlib's closure-order theorem discharge every face point.
Codex AI; Mathlib continuity/closure proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem actual_closed_halfspace_jet_norm_bound_of_open_bound
    {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    (J : EuclideanSpace ℝ (Fin (m+1)) → F)
    (P : EuclideanSpace ℝ (Fin (m+1))) (r N : ℝ)
    (hJ : ContinuousOn J (ball P r ∩ {x | 0 ≤ x (Fin.last m)}))
    (hBound : ∀ x ∈ ball P r ∩ HalfSpace.upper (m+1),‖J x‖ ≤ N) :
    ∀ x ∈ ball P r ∩ {x | 0 ≤ x (Fin.last m)},‖J x‖ ≤ N := by
  intro x hx
  let T := ball P r ∩ HalfSpace.upper (m+1)
  have hTClosed : T ⊆ ball P r ∩ {y | 0 ≤ y (Fin.last m)} := by
    intro y hy
    exact ⟨hy.1,(show 0 ≤ y (Fin.last m) from le_of_lt hy.2)⟩
  have hxClosure : x ∈ closure T :=
    actual_open_ball_closed_upper_subset_halfball_closure P r hx
  exact ContinuousWithinAt.closure_le hxClosure
    (((hJ x hx).norm).mono hTClosed) continuousWithinAt_const hBound

end WeightedCalderon.CriticalRegularity
