module

public import ForcingHolderRange
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.MeanSquare
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Quadratic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Actual Holder representative for bounded-load uniformly elliptic weak equations

The true inhomogeneous essential-range decay yields a Campanato estimate
and an actual continuous Holder representative of the H1 Sobolev class.
Both the actual bounded load and an actual essential value bound are
explicit; later capped-gradient applications must derive those bounds.
The positive ellipticity constants are retained, including any genuine
regularization dependence. This proves no original critical-gradient
continuity by itself. Adapted from PDEAtlas Team's Apache-2.0 homogeneous
HolderSolution proof with the full bounded-load contribution retained.
New assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem bounded_range_meanSquare_le {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hv : MemLp v 2 (volume.restrict (ball x r))) {c M : ℝ}
    (hbound : ∀ᵐ y ∂volume.restrict (ball x r), |v y-c| ≤ M) :
    (⨍ y in ball x r, ‖v y - ⨍ w in ball x r, v w‖ ^ 2) ≤ M ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply (setAverage_norm_sub_average_sq_le hv c).trans
  calc
    _ ≤ ⨍ _y in ball x r, M ^ 2 := by
      simp only [setAverage_eq,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
      apply integral_mono_ae (hv.sub (memLp_const c)).norm.integrable_sq (integrable_const _)
      filter_upwards [hbound] with y hy
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    _ = _ := setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne _

theorem exists_holder_representative_of_bounded_weak_equation
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ γ : NNReal, 0 < γ ∧ γ < 1 ∧
      ∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → Bornology.IsBounded W →
      ∀ (A : Fin n → Fin n → DerivLp n ∞ W),
      (∀ i j, ‖A i j‖ ≤ Λ) → AEUniformlyElliptic A α →
      ∀ (f : DerivLp n 2 W) (u : WkpSpaceOn n 1 2 W), IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n W, ‖f x‖ ≤ M) →
      ∀ N : ℝ, 0 < N → (∀ᵐ x ∂domainMeasure n W, |wkpBaseCoordinateCLM u x| ≤ N) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ball z R ⊆ W →
        ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : NNReal), Continuous g ∧
          HolderOnWith K γ g (ball z (R/64)) ∧
          g =ᵐ[volume.restrict (ball z (R/64))] wkpBaseCoordinateCLM u := by
  obtain ⟨γ,C,D,hγ,hγ1,hC,hD,hdecay⟩ :=
    exists_holder_essential_range_decay_of_bounded_load hq2 hq hα hΛ
  refine ⟨γ,hγ,hγ1,?_⟩
  intro W hW hWb A hAΛ hA f u hu M hM hf N hN hbound z R hR hball
  letI : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := W.indicator (wkpBaseCoordinateCLM u)
  have hv : MemLp v 2 volume :=
    (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hrep {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hxs : ball x s ⊆ W) :
      v =ᵐ[volume.restrict (ball x s)] wkpBaseCoordinateCLM u :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono (fun y hy => indicator_of_mem (hxs hy) _)
  let ρ := R/8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let Q : NNReal := ⟨C*(N+D*ρ^2*M)/ρ^(γ : ℝ),by positivity⟩
  have hcamp (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball z ρ) (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) :
      (⨍ y in closedBall x s, ‖v y - ⨍ w in closedBall x s, v w‖ ^ 2) ≤
        (Q*s^(γ : ℝ)) ^ 2 := by
    have hxhalf : ball x ρ ⊆ ball z (R/2) := ball_subset_ball' (by
      have hx' := mem_ball.mp hx
      dsimp only [ρ] at *
      linarith)
    have hxW : ball x ρ ⊆ W := hxhalf.trans ((ball_subset_ball (by linarith)).trans hball)
    have hxbound : ∀ᵐ y ∂volume.restrict (ball x ρ), |wkpBaseCoordinateCLM u y-0| ≤ N := by
      simpa only [sub_zero] using hbound.filter_mono (ae_mono (domainMeasure_le hxW))
    obtain ⟨d,hd⟩ := hdecay W A hAΛ hA f u hu M hM hf x ρ hρ hxW 0 N hN hxbound s hs hsρ
    have hvbound : ∀ᵐ y ∂volume.restrict (ball x s),
        |v y-d| ≤ C*(s/ρ)^(γ : ℝ)*(N+D*ρ^2*M) := by
      filter_upwards [hd,hrep ((ball_subset_ball hsρ).trans hxW)] with y hy heq
      rwa [heq]
    have hmean := bounded_range_meanSquare_le hs (hv.mono_measure Measure.restrict_le_self) hvbound
    have hballs : closedBall x s =ᵐ[volume] ball x s :=
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume x s).le
        isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simp_rw [setAverage_congr hballs]
    apply hmean.trans_eq
    congr 1
    rw [Real.div_rpow hs.le hρ.le]
    change C*(s^(γ : ℝ)/ρ^(γ : ℝ))*(N+D*ρ^2*M) =
      (C*(N+D*ρ^2*M)/ρ^(γ : ℝ))*s^(γ : ℝ)
    ring
  obtain ⟨K,_,hholder⟩ := exists_holderOnWith_representative_of_meanSquare (n := n) hγ
  obtain ⟨g,hg,hgh,hga⟩ := hholder v Q
    (fun _ _ => hv.mono_measure Measure.restrict_le_self) z ρ hρ hcamp
  rw [show ρ/8 = R/64 by dsimp only [ρ]; ring] at hgh hga
  exact ⟨g,K*Q,hg,hgh,hga.trans (hrep ((ball_subset_ball (by linarith)).trans hball))⟩


end WeightedCalderon.CriticalRegularity
