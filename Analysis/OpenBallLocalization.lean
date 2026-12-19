module

public import Mathlib

/-! A genuine relatively compact bounded ball around every point of an open set.
The radius and all closure/compactness inclusions are constructed from openness.
No PDE, ellipticity or analytic regularity certificate is supplied.
Author: Codex AI. Reuse Mathlib metric openness, closed-ball topology
and finite-dimensional properness (Apache-2.0). -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
set_option autoImplicit false

theorem exists_bounded_open_ball_localization
    {n : ℕ} (S : Opens (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) (hq : q ∈ S) :
    ∃ (R : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n))),
      0 < R ∧ (Ω : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball q R ∧
      q ∈ Ω ∧ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp S.isOpen q hq
  let R : ℝ := ε/2
  have hR : 0 < R := half_pos hε
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball q R,Metric.isOpen_ball⟩
  have hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.isBounded_ball
  refine ⟨R,Ω,hR,rfl,Metric.mem_ball_self hR,hb,hb.isCompact_closure,?_⟩
  intro y hy
  apply hεS
  have hyc : y ∈ Metric.closedBall q R :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hy
  have hd : dist y q ≤ R := Metric.mem_closedBall.mp hyc
  apply Metric.mem_ball.mpr
  exact hd.trans_lt (by dsimp only [R]; linarith)

end WeightedCalderon.DistributionRegularity
