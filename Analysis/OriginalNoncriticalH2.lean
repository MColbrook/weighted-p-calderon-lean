module

public import OriginalNoncriticalCappedTail
public import CappedAnnularH2Limit
public import OriginalLocalH1
public import NativeSecondOrderCutoffBounds

/-!
# Actual original H2 near every genuine noncritical weak-gradient point

The genuine original weak Dirichlet data construct capped approximations,
a common noncritical annulus and actual differentiated weak systems.
Actual bounded convergence, cutoff energy and weak graph closure construct
a true second-order native Sobolev graph on a smaller ball. Its value and
first weak gradient are identified with the actual original solution.
The continuous weak-gradient representative is constructed by the already
proved all-p interior C1 theorem in the next public source wrapper.
No approximation, H2, regularized smoothness, derivative equation or
estimate certificate is supplied.
Author: Codex AI; reused actual approximation,
native differentiation/closure and compact-cutoff attributions are retained.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem original_noncritical_point_has_actual_local_H2_graph {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f))
    (a : Space n → Space n) (ha : ContinuousOn a (D.carrier : Set (Space n)))
    (hRep : a =ᵐ[volume.restrict D.carrier] g)
    (z : Space n) (S : ℝ) (hS : 0 < S) (hKΩ : closedBall z S ⊆ D.carrier) (hne : a z ≠ 0) :
    ∃ r : ℝ,0 < r ∧ closedBall z r ⊆ D.carrier ∧
      ∃ V : WkpSpaceOn n 2 2 (ball z r),
        (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) V) : Space n → ℝ)
          =ᵐ[domainMeasure n (ball z r)] u ∧
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) V) : Space n → Space n)
          =ᵐ[domainMeasure n (ball z r)] g := by
  letI : Fact (0 < n) := ⟨by omega⟩
  obtain ⟨b,r,c,B,E,ε,L,U,hb,hbc,hmatch,hr,hBall,hc,hB,hE,
    hε,hε1,hL,hεlim,hLlim,hweak,henergy,hAnnulus,hLimit⟩ :=
    original_noncritical_point_has_actual_capped_annular_tail
      D hn p hp γ hγ f hf u g hu ht a ha hRep z S hS hKΩ hne
  obtain ⟨W0,hW0base,hW0grad⟩ := original_weak_solution_has_local_H1_graph
    D hn p hp γ hγ f hf u g hu ht z r hr hBall
  let s := r/2
  have hs : 0 < s := half_pos hr
  have hsr : s < r := by dsimp only [s]; linarith
  have hNball : ball z s ⊆ ball z r := ball_subset_ball hsr.le
  have hClosed : closedBall z s ⊆ D.carrier :=
    (closedBall_subset_closedBall hsr.le).trans hBall
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_ball_cutoffs_with_native_first_second_bounds (n := n)
  obtain ⟨η,hη,hone,_,_⟩ := hCutoff z s r hs hsr
  have hLimitW : ∀ᵐ x ∂domainMeasure n (ball z r),
      Tendsto (fun j => wkpGradientCLM (U j) x) atTop (𝓝 (wkpGradientCLM W0 x)) := by
    filter_upwards [hLimit.filter_mono (ae_mono (domainMeasure_le (ball_subset_closedBall.trans hBall))),
      hW0grad] with x hx hRepX
    rw [hRepX]
    exact hx
  obtain ⟨V,hV⟩ := exists_native_H2_of_actual_capped_annular_gradient_limit
    D.carrier.isOpen D.bounded D.nonempty z r hr hBall isOpen_ball hNball p hp b hb hbc
      E c B hE hc hB ε L hε hε1 hL U hweak henergy hAnnulus W0 hLimitW η hη
        (fun x hx => hone x (ball_subset_closedBall hx))
  refine ⟨s,hs,hClosed,V,?_,?_⟩
  · rw [hV]
    exact (restrictCLM_apply_ae isOpen_ball.measurableSet hNball W0 (baseIndex n 1)).trans
      (hW0base.filter_mono (ae_mono (domainMeasure_le hNball)))
  · rw [hV]
    exact (wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet hNball W0).trans
      (hW0grad.filter_mono (ae_mono (domainMeasure_le hNball)))


end WeightedCalderon.CriticalRegularity
