module

public import QuarterBallRadii
public import CappedGradientAlternativeData
public import NativeLocalizedGradientClass

/-!
# Genuine nested-gradient amplitude recurrence

Every local graph is the actual restriction of one native H1 state.
The true local infinity classes are identified on nested domains by AE
weak-gradient uniqueness. Exact recursive radii match the genuine PDE
half-ball output. The proved amplitude-or-collar conclusion at each
scale therefore gives an actual norm recurrence or an actual collar for
the ambient weak gradient. The original source wrapper supplies the
local alternatives; this lemma does not postulate a regularity estimate.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem quarterBall_subset_ambient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) (hBall : closedBall z R ⊆ Ω) (j : ℕ) :
    ball z (quarterRadius R j) ⊆ Ω :=
  ball_subset_closedBall.trans ((closedBall_subset_closedBall (quarterRadius_le hR j)).trans hBall)

theorem native_nested_gradient_amplitude_recurrence
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (z : EuclideanSpace ℝ (Fin n)) {R R0 τ k0 B0 : ℝ}
    (hR : 0 < R) (hRR0 : R ≤ R0) (hBall : closedBall z R ⊆ Ω)
    (W : ∀ j : ℕ,WkpSpaceOn n 2 2 (ball z (quarterRadius R j)))
    (Q : ∀ j : ℕ,Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n (ball z (quarterRadius R j))))
    (hW : ∀ j,lowerOrderCLM (by omega : 1 ≤ 2) (W j)=restrictCLM isOpen_ball.measurableSet
      (quarterBall_subset_ambient z hR.le hBall j) U)
    (hQ : ∀ j,(Q j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n (ball z (quarterRadius R j))]
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)))
    (hQB : ∀ j,‖Q j‖ ≤ B0)
    (hAlternative : ∀ j,‖Q j‖=0 ∨ NativeAmplitudeOrCollar (W j) (Q j) R0 τ k0) :
    let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
    (∀ j,0 ≤ A j) ∧ A 0 ≤ B0 ∧ (∀ j,A (j+1) ≤ A j) ∧
      ∀ j,A (j+1) ≤ τ*A j ∨
        (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),k0*A j ≤ ‖wkpGradientCLM U x‖) := by
  let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
  have hSub (j : ℕ) : ball z (quarterRadius R (j+1)) ⊆ ball z (quarterRadius R j) :=
    ball_subset_ball ((quarterRadius_antitone hR.le) (Nat.le_succ j))
  have hAmbient (j : ℕ) : (Q j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n (ball z (quarterRadius R j))] wkpGradientCLM U :=
    native_actual_local_gradient_class_ambient_ae isOpen_ball.measurableSet
      (quarterBall_subset_ambient z hR.le hBall j) U (W j) (hW j) (Q j) (hQ j)
  have hNext (j : ℕ) : Q (j+1)=nativeRestrictedVectorClass (domainMeasure_le (hSub j)) (Q j) := by
    apply Lp.ext
    filter_upwards [hAmbient (j+1),(hAmbient j).filter_mono (ae_mono (domainMeasure_le (hSub j))),
      nativeRestrictedVectorClass_ae (domainMeasure_le (hSub j)) (Q j)] with x ht hq hr
    exact ht.trans (hq.symm.trans hr.symm)
  have hMono (j : ℕ) : A (j+1) ≤ A j := by
    dsimp only [A]
    rw [hNext j]
    exact nativeRestrictedVectorClass_maximum_component_le (domainMeasure_le (hSub j)) (Q j)
  refine ⟨fun _ => norm_nonneg _,
    (native_maximum_component_amplitude_le_vector _ (Q 0)).trans (hQB 0),hMono,?_⟩
  intro j
  rcases hAlternative j with hzero | hAlt
  · have hAzero : A j=0 :=
      le_antisymm ((native_maximum_component_amplitude_le_vector _ (Q j)).trans_eq hzero) (norm_nonneg _)
    apply Or.inl
    change A (j+1) ≤ τ*A j
    simpa only [hAzero,mul_zero] using hMono j
  · have hrj : 0 < quarterRadius R j := quarterRadius_pos hR j
    have hPhysical : quarterRadius R j/2 ≤ R0 := by
      have hh := (quarterRadius_le hR.le j).trans hRR0
      linarith
    have hball : ball z ((quarterRadius R j/2)*2) ⊆ ball z (quarterRadius R j) :=
      ball_subset_ball (le_of_eq (by ring))
    rcases hAlt z (quarterRadius R j/2) (by positivity) hPhysical hball with hCollar | hDrop
    · apply Or.inr
      have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n (ball z (quarterRadius R j))] wkpGradientCLM U := by
        rw [hW j]
        exact wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet
          (quarterBall_subset_ambient z hR.le hBall j) U
      change ∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),
        k0*A j ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) x‖ at hCollar
      filter_upwards [hCollar,hGrad.filter_mono (ae_mono (domainMeasure_le (hSub j)))] with x hx hg
      rwa [hg] at hx
    · obtain ⟨Qr,hQr,hDrop⟩ := hDrop
      change Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n (ball z (quarterRadius R (j+1)))) at Qr
      have heq : Q (j+1)=Qr := by
        apply Lp.ext
        filter_upwards [hAmbient (j+1),(hAmbient j).filter_mono (ae_mono (domainMeasure_le (hSub j))),hQr]
          with x ht hq hr
        exact ht.trans (hq.symm.trans hr.symm)
      apply Or.inl
      dsimp only [A]
      rw [heq]
      exact hDrop


end WeightedCalderon.CriticalRegularity
