module

public import NativeNestedGradientRecurrence
public import AllCappedGradientAlternativeData

/-!
# Actual original-data capped PDE family on all nested quarter balls

The original weighted capped H1 equation and energy construct every local
H2 graph and actual vector infinity class. Every ball atlas and domain
inclusion is derived from the genuine compact interior ball. The proved
uniform source alternative supplies every scale. The resulting recurrence
is for the true maximum-component norms, with a genuine ambient weak-
gradient collar as its only alternate event. No family, normalized PDE,
coefficient budget, recurrence or high regularity premise is supplied.
Author: Codex AI. This all-p extension reuses the full
preceding p>=2 proof body, with its source construction replaced by the
actual all-p singular/degenerate primitive positivity theorem.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_nested_gradient_family_all {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ B0 R0 τ ρ C B : ℝ,0 < B0 ∧ 0 < R0 ∧ R0 ≤ 1 ∧ k1 < τ ∧ τ < 1 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ B ∧
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R),R ≤ R0 →
      ∀ hBallK : closedBall z R ⊆ K,
      ∃ (W : ∀ j : ℕ,WkpSpaceOn n 2 2 (ball z (quarterRadius R j)))
        (Q : ∀ j : ℕ,Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n (ball z (quarterRadius R j)))),
        (∀ j,lowerOrderCLM (by omega : 1 ≤ 2) (W j)=restrictCLM isOpen_ball.measurableSet
          (quarterBall_subset_ambient z hR.le (hBallK.trans hKΩ) j) U) ∧
        (∀ j,(Q j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n (ball z (quarterRadius R j))]
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j))) ∧
        (∀ j,‖Q j‖ ≤ B0) ∧
        (∀ j,∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R j)),
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) x‖ ≤ ‖Q j‖) ∧
        (∀ j,((‖Q j‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            =ᵐ[domainMeasure n (ball z (quarterRadius R j))] (fun _ => 0)) ∨
          (0 < ‖Q j‖ ∧ NativeAmplitudeOrCollar (W j) (Q j) R0 τ k0 ∧
            NativeCollarDecay (W j) (Q j) ρ C B k0))) ∧
        let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
        (∀ j,0 ≤ A j) ∧ A 0 ≤ B0 ∧ (∀ j,A (j+1) ≤ A j) ∧
          ∀ j,A (j+1) ≤ τ*A j ∨
            (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),k0*A j ≤ ‖wkpGradientCLM U x‖) := by
  obtain ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,hSystem⟩ :=
    exists_actual_capped_uniform_gradient_alternative_data_all hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  refine ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,?_⟩
  intro ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  have hFamily (j : ℕ) :
      ∃ (W : WkpSpaceOn n 2 2 (ball z (quarterRadius R j)))
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n (ball z (quarterRadius R j)))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM isOpen_ball.measurableSet
          (quarterBall_subset_ambient z hR.le (hBallK.trans hKΩ) j) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n (ball z (quarterRadius R j))]
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R j)),
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            =ᵐ[domainMeasure n (ball z (quarterRadius R j))] (fun _ => 0)) ∨
          (0 < ‖Q‖ ∧ NativeAmplitudeOrCollar W Q R0 τ k0 ∧ NativeCollarDecay W Q ρ C B k0)) := by
    letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (quarterRadius R j)) :=
      Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z (quarterRadius_pos hR j))
    exact hSystem (ball z (quarterRadius R j))
      ((quarterBall_closure_subset_initial z hR.le j).trans hBallK) ε L hε hε1 hL U hweak henergy
  choose W Q hW hQ hQB hQcap hCase using hFamily
  have hAlt (j : ℕ) : ‖Q j‖=0 ∨ NativeAmplitudeOrCollar (W j) (Q j) R0 τ k0 := by
    rcases hCase j with hzero | ⟨_,hAlternative,_⟩
    · exact Or.inl hzero.1
    · exact Or.inr hAlternative
  exact ⟨W,Q,hW,hQ,hQB,hQcap,hCase,native_nested_gradient_amplitude_recurrence U z hR hRR0
    (hBallK.trans hKΩ) W Q hW hQ hQB hAlt⟩


end WeightedCalderon.CriticalRegularity
