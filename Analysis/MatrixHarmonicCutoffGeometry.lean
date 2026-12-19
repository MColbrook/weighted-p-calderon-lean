module

public import MatrixSmoothSourceCutoffState

/-! Genuine nested annular cutoff geometry inside any open Euclidean domain.
Every open/compact/support/plateau/separation clause needed by the actual
harmonic distribution estimates is CONSTRUCTED from one metric ball and a
proved smooth plateau cutoff. No analytic regularity conclusion is a field.
AI-author Codex AI; Mathlib proper-space ball geometry and
CalderonN.Elliptic.exists_plateau_cutoff retain their attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrix_harmonic_cutoff_geometry
    (Ω : Opens E) (q : E) (hq : q ∈ (Ω : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ Ω ∧
      ∃ (K : Compacts E), (O : Set E) ⊆ (K : Set E) ∧
      ∃ (V : Set E), IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ (Ω : Set E) ∧
      ∃ (U : Set E), IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
        Disjoint (K : Set E) U ∧
      ∃ (L : Compacts E), (L : Set E) ⊆ U ∧
      ∃ (χ : E → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∃ (W : Set E), IsOpen W ∧ (O : Set E) ⊆ W ∧
        (∀ x ∈ W, χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) ∧
        tsupport χ \ W ⊆ (L : Set E) := by
  obtain ⟨ε,hε,hεΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen q hq
  let r : ℝ := ε/8
  have hr : 0 < r := by dsimp only [r]; linarith
  let O : Opens E := ⟨Metric.ball q r,Metric.isOpen_ball⟩
  let K : Compacts E := ⟨Metric.closedBall q (2*r),isCompact_closedBall _ _⟩
  let V : Set E := Metric.ball q (7*r)
  let U : Set E := Metric.ball q (6*r) \ Metric.closedBall q (5*r/2)
  let L : Compacts E :=
    ⟨Metric.closedBall q (5*r) \ Metric.ball q (3*r),
      (isCompact_closedBall _ _).diff Metric.isOpen_ball⟩
  have hVc : IsCompact (closure V) :=
    (isCompact_closedBall q (7*r)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hVΩ : closure V ⊆ (Ω : Set E) := by
    apply (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    exact (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hεΩ
  have hU : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hclU : closure U ⊆ Metric.closedBall q (6*r) :=
    closure_minimal (sdiff_subset.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hUc : IsCompact (closure U) :=
    (isCompact_closedBall q (6*r)).of_isClosed_subset isClosed_closure hclU
  have hUV : closure U ⊆ V :=
    hclU.trans (Metric.closedBall_subset_ball (by linarith))
  have hKU : Disjoint (K : Set E) U := by
    apply disjoint_left.mpr
    intro x hxK hxU
    exact hxU.2 ((Metric.closedBall_subset_closedBall (by linarith)) hxK)
  have hLU : (L : Set E) ⊆ U := by
    intro x hx
    refine ⟨(Metric.closedBall_subset_ball (by linarith)) hx.1,?_⟩
    intro hxb
    exact hx.2 ((Metric.closedBall_subset_ball (by linarith)) hxb)
  have hcore : Metric.closedBall q (3*r) ⊆ Metric.ball q (5*r) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χ,hχ,hχc,hχB,hχone⟩ := CalderonN.Elliptic.exists_plateau_cutoff
    Metric.isOpen_ball (isCompact_closedBall q (3*r)) hcore
  let W : Set E := Metric.ball q (3*r)
  refine ⟨O,Metric.mem_ball_self hr,?_,K,?_,V,Metric.isOpen_ball,hVc,hVΩ,
    U,hU,hUc,hUV,hKU,L,hLU,χ,hχ,hχc,?_,W,Metric.isOpen_ball,?_,?_,?_⟩
  · exact (Metric.ball_subset_ball (by dsimp only [r]; linarith)).trans hεΩ
  · exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))
  · exact hχB.trans (Metric.ball_subset_ball (by linarith))
  · exact Metric.ball_subset_ball (by linarith)
  · intro x hx
    exact hχone x (Metric.ball_subset_closedBall hx)
  · intro x hx
    exact ⟨Metric.ball_subset_closedBall (hχB hx.1),hx.2⟩

end WeightedCalderon.DistributionRegularity
end
