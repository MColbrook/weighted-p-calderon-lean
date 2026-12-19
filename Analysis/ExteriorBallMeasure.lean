module

public import DefiningFunctionExteriorBall
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual exterior-volume lower bounds from defining-function exterior balls.
Haar scaling gives the literal real R^n factor and a positive fraction of
an ambient ball outside the physical domain. Constants precede the radius
at each given boundary point; no whole-boundary uniform constant is assumed
or claimed. Author: Codex AI. Reuse: Mathlib actual
Haar ball scaling, finite positive ball measure and measure monotonicity;
the exterior balls are proved from the original domain's defining function. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

 theorem euclidean_real_ball_mul {n : ℕ} (P : Space n) {c : ℝ} (hc : 0<c) (R : ℝ) :
    volume.real (ball P (c*R))=c^n*volume.real (ball (0 : Space n) R) := by
  change (volume (ball P (c*R))).toReal=_
  rw [Measure.addHaar_ball_mul_of_pos volume P hc R,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  simp only [finrank_euclideanSpace,Fintype.card_fin]
  rfl

 theorem SmoothBoundedDomain.exists_exterior_volume_power_lower {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P∈frontier (D.carrier : Set (Space (m+1)))) :
    ∃ β R0 : ℝ,0<β ∧ 0<R0 ∧ ∀ R : ℝ,0<R → R<R0 →
      β*R^(m+1)≤volume.real (ball P R \ (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨v,c,R0,hv,hc,hc1,hR0,hballs⟩ := D.exists_exterior_ball_at_boundary P hP
  have hV : 0<volume.real (ball (0 : Space (m+1)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let β := c^(m+1)*volume.real (ball (0 : Space (m+1)) 1)
  refine ⟨β,R0,mul_pos (pow_pos hc _) hV,hR0,?_⟩
  intro R hR hRR
  have hfinite : volume (ball P R \ (D.carrier : Set (Space (m+1))))≠∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hm := ENNReal.toReal_mono hfinite (measure_mono (hballs R hR hRR))
  have hscale : volume.real (ball (P+(R/2) • v) (c*R))=β*R^(m+1) := by
    rw [euclidean_real_ball_mul _ hc R]
    have hRscale := euclidean_real_ball_mul (0 : Space (m+1)) hR 1
    simp only [mul_one] at hRscale
    rw [hRscale]
    dsimp only [β]
    ring
  exact hscale.symm.trans_le hm

 theorem SmoothBoundedDomain.exists_exterior_volume_fraction {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (P : Space (m+1))
    (hP : P∈frontier (D.carrier : Set (Space (m+1)))) :
    ∃ β R0 : ℝ,0<β ∧ 0<R0 ∧ ∀ R : ℝ,0<R → R<R0 →
      β*volume.real (ball P R)≤volume.real (ball P R \ (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨v,c,R0,hv,hc,hc1,hR0,hballs⟩ := D.exists_exterior_ball_at_boundary P hP
  refine ⟨c^(m+1),R0,pow_pos hc _,hR0,?_⟩
  intro R hR hRR
  have hfinite : volume (ball P R \ (D.carrier : Set (Space (m+1))))≠∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hm := ENNReal.toReal_mono hfinite (measure_mono (hballs R hR hRR))
  have hscale : volume.real (ball (P+(R/2) • v) (c*R))=c^(m+1)*volume.real (ball P R) := by
    rw [euclidean_real_ball_mul _ hc R,Measure.addHaar_real_ball_center volume P R]
  exact hscale.symm.trans_le hm

end WeightedCalderon.WeakProblem
