module

public import BallMeanEnergy
public import CappedWeightedSobolevGain
public import ForcingHolderRepresentative
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-!
# Actual Lipschitz representatives from bounded native weak gradients

The genuine ball Poincare theorem and the proved Campanato reconstruction
construct a continuous locally Lipschitz representative of an H1 scalar
whose actual native weak gradient is essentially bounded. No scalar
continuity, pointwise derivative, or representative is supplied.
Attribution: pinned PDEAtlas Team ball Poincare and Campanato theorems,
Apache-2.0; the squared Poincare conversion by Codex AI.
New normalized energy and representative assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem exists_ball_meanSquare_bound_of_bounded_gradient {n : ℕ} [Fact (0 < n)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (U : WkpSpaceOn n 1 2 (ball z r)) (N : ℝ), 0 ≤ N →
      (∀ᵐ x ∂domainMeasure n (ball z r), ‖wkpGradientCLM U x‖ ≤ N) →
      (⨍ y in ball z r, ‖wkpBaseCoordinateCLM U y -
        ⨍ w in ball z r, wkpBaseCoordinateCLM U w‖ ^ 2) ≤ (C*r*N) ^ 2 := by
  obtain ⟨C,hC,hP⟩ := WeightedCalderon.AnchoredBall.exists_ball_mean_energy_bound (n := n)
  refine ⟨C,hC,?_⟩
  intro z r hr U N hN hcap
  letI : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  let μ := domainMeasure n (ball z r)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hgi : Integrable (fun x => ‖wkpGradientCLM U x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp (wkpGradientCLM U)).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hgrad : (⨍ x, ‖wkpGradientCLM U x‖ ^ 2 ∂μ) ≤ N^2 := by
    calc
      _ ≤ ⨍ _x, N^2 ∂μ := by
        simp only [average_eq,smul_eq_mul]
        apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
        exact integral_mono_ae hgi (integrable_const _) (hcap.mono fun x hx =>
          pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = _ := setAverage_const (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne _
  have hp := hP z r hr U
  rw [real_L2_norm_sq_integral μ (wkpGradientCLM U)] at hp
  have hav := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (measureReal_nonneg (μ := μ) (s := univ)))
  have hmean : (⨍ y in ball z r, ‖wkpBaseCoordinateCLM U y -
      ⨍ w in ball z r, wkpBaseCoordinateCLM U w‖ ^ 2) ≤
      (C*r)^2 * (⨍ x, ‖wkpGradientCLM U x‖^2 ∂μ) := by
    let I : ℝ := ∫ y, (wkpBaseCoordinateCLM U y -
      ⨍ w in ball z r, wkpBaseCoordinateCLM U w)^2 ∂μ
    let J : ℝ := ∫ y, ‖wkpGradientCLM U y‖^2 ∂μ
    have hvar : (⨍ y in ball z r, ‖wkpBaseCoordinateCLM U y -
        ⨍ w in ball z r, wkpBaseCoordinateCLM U w‖^2) = (μ.real univ)⁻¹*I := by
      rw [average_eq]
      simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs]
      rfl
    have hgavg : (⨍ y, ‖wkpGradientCLM U y‖^2 ∂μ) = (μ.real univ)⁻¹*J := by
      rw [average_eq]
      rfl
    rw [hvar,hgavg]
    change (μ.real univ)⁻¹*I ≤ (μ.real univ)⁻¹*((C*r)^2*J) at hav
    exact hav.trans_eq (by ring)
  calc
    _ ≤ (C*r)^2 * (⨍ x, ‖wkpGradientCLM U x‖^2 ∂μ) := hmean
    _ ≤ (C*r)^2*N^2 := mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = _ := by ring

theorem exists_lipschitz_representative_of_bounded_native_gradient
    {n : ℕ} [Fact (0 < n)] {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (U : WkpSpaceOn n 1 2 W) (N : ℝ) (hN : 0 ≤ N)
    (hcap : ∀ᵐ x ∂domainMeasure n W, ‖wkpGradientCLM U x‖ ≤ N)
    (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) (hball : ball z R ⊆ W) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : NNReal),
      Continuous g ∧ HolderOnWith K 1 g (ball z (R/32)) ∧
      g =ᵐ[volume.restrict (ball z (R/32))] wkpBaseCoordinateCLM U := by
  letI : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  obtain ⟨C,hC,hP⟩ := exists_ball_meanSquare_bound_of_bounded_gradient (n := n)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := W.indicator (wkpBaseCoordinateCLM U)
  have hv : MemLp v 2 volume :=
    (memLp_indicator_iff_restrict hW.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hrep {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hxs : ball x s ⊆ W) :
      v =ᵐ[volume.restrict (ball x s)] wkpBaseCoordinateCLM U :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono (fun y hy => indicator_of_mem (hxs hy) _)
  let ρ := R/4
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let Q : NNReal := ⟨C*N,mul_nonneg hC.le hN⟩
  have hcamp (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball z ρ) (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) :
      (⨍ y in closedBall x s, ‖v y - ⨍ w in closedBall x s, v w‖ ^ 2) ≤
        (Q*s^((1 : NNReal) : ℝ)) ^ 2 := by
    have hxW : ball x s ⊆ W := (ball_subset_ball' (by
      have hx' := mem_ball.mp hx
      dsimp only [ρ] at *
      linarith)).trans hball
    let V : WkpSpaceOn n 1 2 (ball x s) := restrictCLM isOpen_ball.measurableSet hxW U
    have hbase : v =ᵐ[volume.restrict (ball x s)] wkpBaseCoordinateCLM V := by
      exact (hrep hxW).trans (restrictCLM_apply_ae isOpen_ball.measurableSet hxW U (baseIndex n 1)).symm
    have hgrad : ∀ᵐ y ∂domainMeasure n (ball x s), ‖wkpGradientCLM V y‖ ≤ N := by
      filter_upwards [hcap.filter_mono (ae_mono (domainMeasure_le hxW)),
        wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet hxW U] with y hy heq
      rwa [heq]
    have hp := hP x s hs V N hN hgrad
    have hm : (⨍ w in ball x s, v w) = ⨍ w in ball x s, wkpBaseCoordinateCLM V w := average_congr hbase
    have hvmean : (⨍ y in ball x s, ‖v y - ⨍ w in ball x s, v w‖ ^ 2) =
        (⨍ y in ball x s, ‖wkpBaseCoordinateCLM V y - ⨍ w in ball x s, wkpBaseCoordinateCLM V w‖ ^ 2) :=
      average_congr (hbase.mono fun y hy => by dsimp only; rw [hy,hm])
    have hballs : closedBall x s =ᵐ[volume] ball x s :=
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume x s).le
        isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simp_rw [setAverage_congr hballs]
    rw [hvmean]
    apply hp.trans_eq
    simp only [NNReal.coe_one,Real.rpow_one]
    change (C*s*N)^2 = ((C*N)*s)^2
    ring
  obtain ⟨K,_,hholder⟩ := exists_holderOnWith_representative_of_meanSquare (n := n) (by norm_num : (0 : NNReal) < 1)
  obtain ⟨g,hg,hgh,hga⟩ := hholder v Q
    (fun _ _ => hv.mono_measure Measure.restrict_le_self) z ρ hρ hcamp
  rw [show ρ/8 = R/32 by dsimp only [ρ]; ring] at hgh hga
  exact ⟨g,K*Q,hg,hgh,hga.trans (hrep ((ball_subset_ball (by linarith)).trans hball))⟩


end WeightedCalderon.CriticalRegularity
