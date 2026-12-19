module

public import AllCappedNestedGradientFamily

/-!
# Uniform actual finite stopping for the original-data capped gradient family

For each true positive amplitude target, one finite index N is chosen
before epsilon/L, the actual weak state, centre and initial interior
radius. Every nested graph/class is constructed from the true capped
PDE. Either the actual maximum-component norm at N is small, or a true
ambient weak-gradient collar occurs at a strictly earlier scale. The
full genuine graph identities and collar-decay properties are retained.
No sequence, recurrence, scale certificate or regularity estimate is an
extra source premise. Author: Codex AI. This all-p extension reuses the full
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

theorem exists_actual_capped_finite_gradient_stopping_all {n : ℕ} [Fact (0 < n)]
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
      ∀ η : ℝ,0 < η → ∃ N : ℕ,∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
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
        (nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R N))) (Q N) ≤ η ∨
          ∃ j : ℕ,j<N ∧ (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),
            k0*nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j) ≤
              ‖wkpGradientCLM U x‖)) := by
  obtain ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,hFamily⟩ :=
    exists_actual_capped_nested_gradient_family_all hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  refine ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,?_⟩
  intro η hη
  have hτ : 0 ≤ τ := by linarith
  obtain ⟨N,hN⟩ := exists_uniform_finite_amplitude_threshold_or_event (B := B0) hτ hτ1 hη
  refine ⟨N,?_⟩
  intro ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase,hRec⟩ :=
    hFamily ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  refine ⟨W,Q,hW,hQ,hQB,hQcap,hCase,?_⟩
  obtain ⟨_,hA0,_,hStep⟩ := hRec
  let A (j : ℕ) := nativeMaximumComponentAmplitude (domainMeasure n (ball z (quarterRadius R j))) (Q j)
  let P (j : ℕ) : Prop := ∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),
    k0*A j ≤ ‖wkpGradientCLM U x‖
  exact hN A P hA0 hStep


end WeightedCalderon.CriticalRegularity
