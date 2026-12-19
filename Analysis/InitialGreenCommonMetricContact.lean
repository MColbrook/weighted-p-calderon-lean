module
public import GlobalSmoothBackgroundContinuation
/-! Genuine SAME-metric Green agreement passes through an actual common
cross-boundary ball. Two true Green germs on open N, actual exterior pair
agreement on E intersect N, and a common point in closure E and closure C
construct a connected open interior matching room O inside C intersect N and
a real compact source cap with nonempty open interior. No interior Green
agreement, chosen room/cap, local Green frame or continuation certificate is
supplied. The original source/geometry factories construct these contact facts.
Codex AI; the attributed genuine scalar Green unique-continuation theorem
in both variables, native Green restriction and Mathlib actual open/convex ball
and compact closed-ball geometry are reused. This auxiliary applies to actual
original components and common exterior coefficients; no fixed collar cutoff
is promoted into a Green operator away from its proved region. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_initial_green_matching_region_of_common_metric_contact
    (hn : 2 ≤ m+1)
    (N C E : Set X) (hN : IsOpen N) (hC : IsOpen C) (hE : IsOpen E)
    (P : X) (hPN : P∈N) (hPC : P∈closure C) (hPE : P∈closure E)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric N g)
    (G1 G2 : X×X → ℝ)
    (hG1 : CalderonN.GreenGerm N g G1) (hG2 : CalderonN.GreenGerm N g G2)
    (hExteriorGreen : EqOn G1 G2 (CalderonN.OffDiagonal (E∩N))) :
    ∃ O : Set X,IsOpen O ∧ IsConnected O ∧ O⊆C ∧ O⊆N ∧
      EqOn G1 G2 (CalderonN.OffDiagonal O) ∧
      ∃ (Kcap : Compacts X) (V : Set X),(Kcap : Set X)⊆O ∧
        IsOpen V ∧ V.Nonempty ∧ V⊆(Kcap : Set X) := by
  obtain ⟨r,hr,hBN⟩ := Metric.isOpen_iff.mp hN P hPN
  let B : Set X := ball P r
  have hB : IsOpen B := isOpen_ball
  have hPB : P∈B := mem_ball_self hr
  have hBConn : IsConnected B :=
    ⟨⟨P,hPB⟩,(convex_ball P r).isPreconnected⟩
  obtain ⟨e,heB,heE⟩ := (_root_.mem_closure_iff.mp hPE) B hB hPB
  obtain ⟨s,hs,hEB⟩ := Metric.isOpen_iff.mp (hB.inter hE) e ⟨heB,heE⟩
  let Uext : Set X := ball e s
  have hExt : IsOpen Uext := isOpen_ball
  have hExtConn : IsConnected Uext :=
    ⟨⟨e,mem_ball_self hs⟩,(convex_ball e s).isPreconnected⟩
  have hExtB : Uext⊆B := hEB.trans inter_subset_left
  have hExtEN : Uext⊆E∩N :=
    fun x hx => ⟨(hEB hx).2,hBN (hEB hx).1⟩
  have hGreenExt : EqOn G1 G2 (CalderonN.OffDiagonal Uext) := by
    intro q hq
    exact hExteriorGreen ⟨hExtEN hq.1,hExtEN hq.2.1,hq.2.2⟩
  have hgB : CalderonN.SmoothMetric B g :=
    ⟨fun i j => (hg.1 i j).mono hBN,fun x hx => hg.2 x (hBN hx)⟩
  have hGreenB : EqOn G1 G2 (CalderonN.OffDiagonal B) :=
    greenGerm_eqOn_offDiagonal_of_open_matching hn hB hBConn hExt hExtConn hExtB
      hgB hgB (greenGerm_restrict_open hB hBN hG1)
      (greenGerm_restrict_open hB hBN hG2) (fun _ _ => rfl) hGreenExt
  obtain ⟨q,hqB,hqC⟩ := (_root_.mem_closure_iff.mp hPC) B hB hPB
  obtain ⟨t,ht,hOB⟩ := Metric.isOpen_iff.mp (hB.inter hC) q ⟨hqB,hqC⟩
  let O : Set X := ball q t
  have hO : IsOpen O := isOpen_ball
  have hOConn : IsConnected O :=
    ⟨⟨q,mem_ball_self ht⟩,(convex_ball q t).isPreconnected⟩
  have hOC : O⊆C := hOB.trans inter_subset_right
  have hON : O⊆N := (hOB.trans inter_subset_left).trans hBN
  have hGreenO : EqOn G1 G2 (CalderonN.OffDiagonal O) := by
    intro z hz
    exact hGreenB ⟨(hOB hz.1).1,(hOB hz.2.1).1,hz.2.2⟩
  let Kcap : Compacts X := ⟨closedBall q (t/2),isCompact_closedBall _ _⟩
  let V : Set X := ball q (t/4)
  have hQuarter : 0<t/4 := by linarith
  refine ⟨O,hO,hOConn,hOC,hON,hGreenO,Kcap,V,?_,isOpen_ball,
    ⟨q,mem_ball_self hQuarter⟩,?_⟩
  · intro x hx
    change dist x q<t
    have hd : dist x q≤t/2 := hx
    linarith
  · intro x hx
    change dist x q≤t/2
    have hd : dist x q<t/4 := hx
    linarith

end WeightedCalderon.GreenSource
