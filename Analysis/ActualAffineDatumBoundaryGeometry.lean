module
public import ActualAffineSmoothDatumJetBounds
public import CappedUniformBoundarySize
/-! Common genuine barrier geometry for the entire affine datum segment.
No unknown solution or gradient is supplied. This leaves the subsequent
trace/Moser/original limit assembly explicit. Codex AI;
the attributed defining-function, barrier and compact-budget parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space n

theorem exists_actual_uniform_affine_boundary_size_geometry
    (D : SmoothBoundedDomain n) (p : ℝ) (f h b : E→ℝ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (P : E) (hP : P ∈ frontier (D.carrier : Set E)) :
    ∃ r > 0, ∃ C > 0, ∀ t : ℝ,|t| ≤ 1 →
      ∃ g : BoundarySizeGeometry D (f+t•h) b P,
        g.radius=r ∧ boundarySizeGeometryConstant p g ≤ C := by
  obtain ⟨g0⟩ := exists_actual_boundary_size_geometry D (fun _=>0) b contDiff_const hb P hP
  let K := closedBall P (3*g0.radius)
  obtain ⟨Bpos,hBpos,hPos⟩ := exists_actual_uniform_affine_smooth_datum_C2_budget
    K (isCompact_closedBall _ _) f h hf hh
  obtain ⟨Bneg,hBneg,hNeg⟩ := exists_actual_uniform_affine_smooth_datum_C2_budget
    K (isCompact_closedBall _ _) (-f) (-h) hf.neg hh.neg
  obtain ⟨BM,hBM,hScalar⟩ := exists_actual_uniform_affine_smooth_datum_C2_budget
    (closure (D.carrier : Set E)) D.bounded.isCompact_closure f h hf hh
  let B := Bpos+Bneg+BM
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBp : Bpos ≤ B := by dsimp [B]; linarith
  have hBn : Bneg ≤ B := by dsimp [B]; linarith
  have hBs : BM ≤ B := by dsimp [B]; linarith
  let c0 :=
    let Q := 2*B/g0.radius^2
    let Da := B+2*Q*g0.radius
    let Fa := B+2*Q*‖ContinuousLinearMap.id ℝ E‖
    let k := boundaryBarrierSlope n p g0.floor g0.hessBudget g0.weightBudget g0.gradBudget
    let A := boundaryBarrierAmplitude n p g0.floor Fa g0.hessBudget g0.weightBudget Da g0.gradBudget g0.valueBudget
    Q*g0.radius+A*k*(g0.lip:ℝ)
  refine ⟨g0.radius,g0.radius_pos,1+|c0|,by positivity,?_⟩
  intro t ht
  have hfn : (-f)+t•(-h) = -(f+t•h) := by module
  let g : BoundarySizeGeometry D (f+t•h) b P := {
    rho := g0.rho,window := g0.window,radius := g0.radius,floor := g0.floor,
    gradBudget := g0.gradBudget,hessBudget := g0.hessBudget,weightBudget := g0.weightBudget,
    datumGradBudget := B,datumHessBudget := B,valueBudget := g0.valueBudget,
    scalarMaximum := B,lip := g0.lip,rho_smooth := g0.rho_smooth,
    radius_pos := g0.radius_pos,floor_pos := g0.floor_pos,
    gradBudget_nonneg := g0.gradBudget_nonneg,hessBudget_nonneg := g0.hessBudget_nonneg,
    weightBudget_nonneg := g0.weightBudget_nonneg,
    datumGradBudget_nonneg := zero_le_one.trans hB,
    datumHessBudget_nonneg := zero_le_one.trans hB,
    scalarMaximum_one_le := hB,rho_lipschitz := g0.rho_lipschitz,
    inward := g0.inward,zero_boundary := g0.zero_boundary,
    datum_bound := fun x hx => (hScalar t ht x hx).1.trans hBs,
    centers := by
      intro Q hQ
      obtain ⟨hρQ,hBall,hJets⟩ := g0.centers Q hQ
      refine ⟨hρQ,hBall,?_⟩
      intro x hx
      have hxK : x ∈ K := by
        rw [mem_closedBall,dist_comm x P]
        have hxQ : dist x Q ≤ g0.radius := hx
        have hQP : dist Q P < g0.radius := hQ.2
        have htri := dist_triangle x Q P
        rw [dist_comm P x]
        linarith [g0.radius_pos]
      have hp := hPos t ht x hxK
      have hn := hNeg t ht x hxK
      rw [hfn] at hn
      obtain ⟨_,_,_,_,hDr,hFloor,hGr,hDb,hVal⟩ := hJets x hx
      exact ⟨hp.2.1.trans hBp,hp.2.2.trans hBp,hn.2.1.trans hBn,hn.2.2.trans hBn,
        hDr,hFloor,hGr,hDb,hVal⟩ }
  refine ⟨g,rfl,?_⟩
  change c0 ≤ 1+|c0|
  linarith [le_abs_self c0]

end WeightedCalderon.CriticalRegularity
end
