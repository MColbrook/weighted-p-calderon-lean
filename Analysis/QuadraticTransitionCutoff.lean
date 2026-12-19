module

public import QuadraticBallLevel
public import PDE.FDeriv.PartialDeriv.Support
public import SmoothTransitionDerivativeBounds

/-!
# Actual smooth quadratic radial cutoffs and their true second coordinate derivative

The transition of the squared-radius level is globally smooth including
the centre. Actual first and second coordinate chain rules expose its
literal derivative formula. Its actual support is contained in the
larger closed ball, and it equals one on the smaller closed ball.
No derivative estimate or cutoff certificate is assumed.
Reuse: Mathlib smooth transition and pinned PDEAtlas coordinate calculus.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Set Metric
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def quadraticTransitionCutoff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.smoothTransition (quadraticBallLevel z r s x)

theorem quadraticTransitionCutoff_contDiff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticTransitionCutoff z r s) :=
  Real.smoothTransition.contDiff.comp (quadraticBallLevel_contDiff z r s)

theorem quadraticTransitionCutoff_partial {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv i (quadraticTransitionCutoff z r s) x=
      PDE.partialDeriv i (quadraticBallLevel z r s) x*
        deriv Real.smoothTransition (quadraticBallLevel z r s x) := by
  have hPhi : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  change PDE.partialDeriv i (fun y => Real.smoothTransition (quadraticBallLevel z r s y)) x=_
  exact PDE.partialDeriv_comp_real i (hPhi.differentiable (by simp) _)
    ((quadraticBallLevel_contDiff z r s).differentiable (by simp) x)

theorem quadraticTransitionCutoff_second_partial {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ) (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.partialDeriv k (PDE.partialDeriv i (quadraticTransitionCutoff z r s)) x=
      PDE.partialDeriv k (PDE.partialDeriv i (quadraticBallLevel z r s)) x*
        deriv Real.smoothTransition (quadraticBallLevel z r s x)+
      PDE.partialDeriv i (quadraticBallLevel z r s) x*
        (PDE.partialDeriv k (quadraticBallLevel z r s) x*
          deriv (deriv Real.smoothTransition) (quadraticBallLevel z r s x)) := by
  have hQ := quadraticBallLevel_contDiff z r s
  have hDF : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have hQi : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i (quadraticBallLevel z r s)) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hQ [i]
  have heq : PDE.partialDeriv i (quadraticTransitionCutoff z r s)=
      fun y => PDE.partialDeriv i (quadraticBallLevel z r s) y*
        deriv Real.smoothTransition (quadraticBallLevel z r s y) :=
    funext (quadraticTransitionCutoff_partial z r s i)
  have hComp : DifferentiableAt ℝ (fun y => deriv Real.smoothTransition (quadraticBallLevel z r s y)) x :=
    (hDF.differentiable (by simp) _).comp x (hQ.differentiable (by simp) x)
  rw [heq,PDE.partialDeriv_mul (hQi.differentiable (by simp) x) hComp,
    PDE.partialDeriv_comp_real k (hDF.differentiable (by simp) _) (hQ.differentiable (by simp) x)]

theorem quadraticTransitionCutoff_tsupport {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    tsupport (quadraticTransitionCutoff z r s) ⊆ closedBall z s := by
  have hs : 0 < s := hr.trans hrs
  have hden : 0 < s^2-r^2 := by nlinarith
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hnorm : s < ‖x-z‖ := lt_of_not_ge (fun h => hn (mem_closedBall_iff_norm.mpr h))
  have hQ : quadraticBallLevel z r s x ≤ 0 := by
    unfold quadraticBallLevel
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    nlinarith [norm_nonneg (x-z)]
  exact hx (Real.smoothTransition.zero_of_nonpos hQ)

theorem quadraticTransitionCutoff_one {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∀ x ∈ closedBall z r,quadraticTransitionCutoff z r s x=1 := by
  have hden : 0 < s^2-r^2 := by nlinarith
  intro x hx
  apply Real.smoothTransition.one_of_one_le
  unfold quadraticBallLevel
  apply (one_le_div hden).mpr
  have hn : ‖x-z‖ ≤ r := mem_closedBall_iff_norm.mp hx
  nlinarith [norm_nonneg (x-z)]

theorem quadraticTransitionCutoff_bounds {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadraticTransitionCutoff z r s x ∧ quadraticTransitionCutoff z r s x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩


end WeightedCalderon.CriticalRegularity
