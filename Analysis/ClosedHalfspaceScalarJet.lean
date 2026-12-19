module
public import ClosedUpperHalfBallGeometry
public import HolderClosureExtension

/-! Genuine relative scalar differentiation at the closed halfspace follows from
actual interior derivatives and their continuous boundary values. We reuse the
pinned Mathlib convex-open derivative-limit theorem on a real local half-ball,
then enlarge the derivative domain by the actual neighborhood inclusion.
This is a scalar derivative theorem, not a vector-extension assertion.
Codex AI; Mathlib FDeriv.Extend is attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem actual_closed_halfspace_derivative_of_continuous_interior_jet
    {m : ℕ} (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J : EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ)
    (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ)
    (hDiff : DifferentiableOn ℝ u (ball P r ∩ HalfSpace.upper (m+1)))
    (hCont : ContinuousOn u (ball P r ∩ {x | 0 ≤ x (Fin.last m)}))
    (hJ : ContinuousOn J (ball P r ∩ {x | 0 ≤ x (Fin.last m)}))
    (hEq : ∀ x ∈ ball P r ∩ HalfSpace.upper (m+1),
      fderiv ℝ u x = J x) :
    ∀ x ∈ ball P r ∩ {x | 0 ≤ x (Fin.last m)},
      HasFDerivWithinAt u (J x) {y | 0 ≤ y (Fin.last m)} x := by
  intro x hx
  let δ := (r-dist x P)/2
  have hδ : 0 < δ := by
    have hxD : dist x P < r := hx.1
    dsimp only [δ]
    linarith only [hxD]
  have hBall : closedBall x δ ⊆ ball P r := by
    intro y hy
    have hd := dist_triangle y x P
    have hyD : dist y x ≤ δ := hy
    change dist y P < r
    dsimp only [δ] at hyD
    have hxD : dist x P < r := hx.1
    linarith only [hd,hyD,hxD]
  let s := ball x δ ∩ HalfSpace.upper (m+1)
  have hs : s ⊆ ball P r ∩ HalfSpace.upper (m+1) := by
    intro y hy
    exact ⟨hBall (ball_subset_closedBall hy.1),hy.2⟩
  have hClosedSubset : closure s ⊆ ball P r ∩ {y | 0 ≤ y (Fin.last m)} := by
    intro y hy
    have hh := actual_upper_halfball_closure_subset x δ hy
    exact ⟨hBall hh.1,hh.2⟩
  have hsBig : s ⊆ ball P r ∩ {y | 0 ≤ y (Fin.last m)} := by
    intro y hy
    exact ⟨(hs hy).1,(show 0 ≤ y (Fin.last m) from le_of_lt hy.2)⟩
  have hJt : Tendsto J (nhdsWithin x s) (nhds (J x)) :=
    (hJ x hx).mono hsBig
  have hEt : (fun y => fderiv ℝ u y) =ᶠ[nhdsWithin x s] J := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hEq y (hs hy)
  have hLocal : HasFDerivWithinAt u (J x) (closure s) x :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv (hDiff.mono hs)
      ((convex_ball x δ).inter actual_convex_upper_halfspace)
      (isOpen_ball.inter (HalfSpace.isOpen_upper (m+1)))
      (fun y hy => (hCont y (hClosedSubset hy)).mono hsBig)
      (hJt.congr' hEt.symm)
  apply hLocal.mono_of_mem_nhdsWithin
  have hMem : ball x δ ∈ nhdsWithin x {y | 0 ≤ y (Fin.last m)} :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
  filter_upwards [hMem,self_mem_nhdsWithin] with y hyBall hyHalf
  exact actual_open_ball_closed_upper_subset_halfball_closure x δ ⟨hyBall,hyHalf⟩

end WeightedCalderon.CriticalRegularity
