module
public import ActualRelativeScalarHolderSuccessor
public import LocalFiniteOrderHalfspaceHolderScalarExtension
public import Mathlib.MeasureTheory.Measure.OpenPos
/-! The SAME C1 scalar gains one finite order from its ACTUAL ambient
gradient reading; genuine relative derivative uniqueness and the finite
scalar reflection extension construct a compact scalar with global top
Holder bound. No vector integration or desired scalar extension is
assumed. This is used on the actual differentiated scalar in the linear
boundary induction. Codex AI, reusing the attributed scalar-successor
isometry and actual finite halfspace extension. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric MeasureTheory SobolevSpace
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_local_scalar_gain_of_gradient_holder
    {n : ℕ} (i : Fin n) (k : ℕ)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P i=0) (s : ℝ) (hs : 0<s)
    (w : EuclideanSpace ℝ (Fin n)→ℝ) (hw : ContDiff ℝ 1 w)
    (G : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ k G) (C a : NNReal) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k G)
      (closedBall P s∩{x | 0≤x i}))
    (hRead : EqOn G (gradient w) (closedBall P s∩{x | 0≤x i})) :
    ∃ (δ : ℝ) (A : NNReal) (θ : EuclideanSpace ℝ (Fin n)→ℝ),
      0<δ ∧ ContDiff ℝ (k+1) θ ∧ HasCompactSupport θ ∧
      HolderWith A a (iteratedFDeriv ℝ (k+1) θ) ∧
      EqOn θ w (ball P δ∩{x | 0≤x i}) := by
  let H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0≤x i}
  let S := H∩ball P s
  have hUnique : UniqueDiffOn ℝ S :=
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i).inter isOpen_ball
  have hSK : S⊆closedBall P s∩H := by
    intro x hx
    exact ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.2).le,hx.1⟩
  obtain ⟨hReg,hJet⟩ := actual_relative_scalar_successor_with_top_holder
    S hUnique k w hw G hG (fun x hx => hRead (hSK hx))
      S (subset_refl _) C a (hTop.mono hSK)
  have hHJet : HolderOnWith C a (iteratedFDerivWithin ℝ (k+1) w H) S := by
    intro x hx y hy
    rw [←iteratedFDerivWithin_inter_open (s := H) isOpen_ball hx.2,
      ←iteratedFDerivWithin_inter_open (s := H) isOpen_ball hy.2]
    exact hJet x hx y hy
  have hPBall : ({P} : Set (EuclideanSpace ℝ (Fin n)))⊆ball P s := by
    intro x hx
    have hxP : x=P := mem_singleton_iff.mp hx
    subst x
    exact mem_ball_self hs
  obtain ⟨V,θ,A,M,hV,hPV,hVS,hθ,hθc,hθS,hEq,hθTop,hM,hBound,hJets⟩ :=
    exists_actual_local_compact_finite_order_halfspace_holder_scalar_extension
      i (k+1) {P} (ball P s) isCompact_singleton isOpen_ball hPBall
      w hReg C a ha hHJet
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hV P (hPV (mem_singleton P))
  refine ⟨δ,A,θ,hδ,hθ,hθc,hθTop,?_⟩
  intro x hx
  exact hEq ⟨hδV hx.1,hx.2⟩

end WeightedCalderon.CriticalRegularity
