module
public import ActualAppendedNormalSmoothTotalChart
public import SecondOrderBallCutoffs

/-! All source cutoff/core hypotheses for one actual face point are
CONSTRUCTED from its true open chart target. The outer scalar cutoff serves
as xi/eta/theta, with actual unit range and one germs on a compact core; a
separate inner cutoff supplies chi. No cutoff, support, core or face-centre
certificate is supplied.
Codex AI; the attributed actual smooth ball-cutoff
construction and real Euclidean geometry are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace SobolevSpace
open SobolevSpace.Trace.HalfSpace
open scoped Topology ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_face_source_cutoffs_and_core
    {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (Q : EuclideanSpace ℝ (Fin (m+1))) (hQt : Q ∈ E.target)
    (hQ0 : Q (Fin.last m) = 0) :
    ∃ (z0 : EuclideanSpace ℝ (Fin m))
      (σ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
      (K V : Set (EuclideanSpace ℝ (Fin (m+1)))),
      Q = joinTangentialNormal (z0,0) ∧
      tsupport σ.toFun ⊆ E.target ∧
      (∀ y ∈ HalfSpace.upper (m+1),|σ.toFun y| ≤ 1) ∧
      IsCompact K ∧ K ⊆ E.target ∧ IsOpen V ∧ K ⊆ V ∧
      tsupport χ.toFun ⊆ K ∧
      (∀ y ∈ K,σ.toFun =ᶠ[nhds y] 1) ∧
      EqOn σ.toFun (fun _ => 1) V ∧
      Q ∈ interior K ∧ χ.toFun =ᶠ[nhds Q] 1 := by
  classical
  obtain ⟨δ,hδ,hδT⟩ := Metric.eventually_nhds_iff.mp (E.open_target.mem_nhds hQt)
  let ρ := δ/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hTargetBall : ball Q (3*ρ) ⊆ E.target := by
    intro y hy
    apply hδT
    have hd : dist y Q < 3*ρ := hy
    dsimp only [ρ] at hd
    linarith only [hd,hδ]
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ :=
    exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨σ,hσSupp,hσOne,hσRange,hσD,hσDD⟩ :=
    hCut Q (2*ρ) (3*ρ) (by positivity) (by linarith only [hρ])
  obtain ⟨χ,hχSupp,hχOne,hχRange,hχD,hχDD⟩ :=
    hCut Q (ρ/4) (ρ/2) (by positivity) (by linarith only [hρ])
  let K := closedBall Q ρ
  let V := ball Q (3*ρ/2)
  let z0 := (splitTangentialNormal Q).1
  have hJoin : joinTangentialNormal (z0,0) = Q := by
    calc
      joinTangentialNormal (z0,0) = joinTangentialNormal (splitTangentialNormal Q) := by
        apply congrArg joinTangentialNormal
        refine Prod.ext ?_ ?_
        · rfl
        · change 0 = Q (Fin.last m)
          exact hQ0.symm
      _ = Q := join_splitTangentialNormal Q
  have hKTarget : K ⊆ E.target := by
    intro y hy
    apply hδT
    have hd : dist y Q ≤ ρ := hy
    dsimp only [ρ] at hd
    linarith only [hd,hδ]
  have hKV : K ⊆ V := by
    intro y hy
    have hd : dist y Q ≤ ρ := hy
    change dist y Q < 3*ρ/2
    linarith only [hd,hρ]
  have hχK : tsupport χ.toFun ⊆ K := by
    intro y hy
    have hd : dist y Q < ρ/2 := hχSupp hy
    change dist y Q ≤ ρ
    linarith only [hd,hρ]
  have hσCore : ∀ y ∈ K,σ.toFun =ᶠ[nhds y] 1 := by
    intro y hy
    have hyInner : y ∈ ball Q (2*ρ) := by
      have hd : dist y Q ≤ ρ := hy
      change dist y Q < 2*ρ
      linarith only [hd,hρ]
    filter_upwards [isOpen_ball.mem_nhds hyInner] with x hx
    exact hσOne x (ball_subset_closedBall hx)
  have hσV : EqOn σ.toFun (fun _ => 1) V := by
    intro y hy
    apply hσOne y
    have hd : dist y Q < 3*ρ/2 := hy
    change dist y Q ≤ 2*ρ
    linarith only [hd,hρ]
  have hQK : Q ∈ interior K := by
    exact (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall)
      (mem_ball_self hρ)
  have hχGerm : χ.toFun =ᶠ[nhds Q] 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ/4))]
      with x hx
    exact hχOne x (ball_subset_closedBall hx)
  refine ⟨z0,σ,χ,K,V,hJoin.symm,hσSupp.trans hTargetBall,?_,
    isCompact_closedBall Q ρ,hKTarget,isOpen_ball,hKV,hχK,hσCore,hσV,hQK,hχGerm⟩
  intro y hy
  rw [abs_of_nonneg (hσRange y).1]
  exact (hσRange y).2

end WeightedCalderon.CriticalRegularity
