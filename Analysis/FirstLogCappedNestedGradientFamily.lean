module
public import FirstLogCappedGradientAlternativeData

/-! Actual nested gradient family under common first log jets and cap.
Each graph is the true restriction of the SAME native H1 state. The actual
norm alternative gives the proved recurrence; no recurrence, collar or
oscillation is an input. Constants precede every domain/coefficient/state
and each interior ball. Attributed adaptation of
CapBoundAllCappedNestedGradientFamily and NativeNestedGradientRecurrence;
the new actual vector-load decay has LINEAR radius error. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000

theorem exists_first_log_uniform_capped_nested_gradient_family
    {n : ℕ} [Fact (0 < n)] (p B J0 J1 : ℝ)
    (hp : 1 < p) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ R0 τ c ρ C M0 : ℝ,
      0 < R0 ∧ R0 ≤ 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 < c ∧ c ≤ 1 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ M0 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ Ω,|b x| ≤ J0) → (∀ x ∈ Ω,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖ ≤ B) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R),R ≤ R0 →
      ∀ hBallΩ : closedBall z R ⊆ Ω,
      ∃ (W : ∀ j : ℕ,WkpSpaceOn n 2 2 (ball z (quarterRadius R j)))
        (Q : ∀ j : ℕ,Lp (EuclideanSpace ℝ (Fin n)) ∞
          (domainMeasure n (ball z (quarterRadius R j)))),
        (∀ j,lowerOrderCLM (by omega : 1 ≤ 2) (W j)=
          restrictCLM isOpen_ball.measurableSet
            (quarterBall_subset_ambient z hR.le hBallΩ j) U) ∧
        (∀ j,(Q j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n (ball z (quarterRadius R j))]
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j))) ∧
        (∀ j,‖Q j‖ ≤ B) ∧
        (∀ j,∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R j)),
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) x‖ ≤ ‖Q j‖) ∧
        (∀ j,((‖Q j‖=0 ∧
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W j)) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n (ball z (quarterRadius R j))] (fun _ => 0)) ∨
          (0 < ‖Q j‖ ∧ NativeAmplitudeOrCollar (W j) (Q j) R0 τ c ∧
            NativeVectorCollarDecay (W j) (Q j) ρ C M0 c))) ∧
        let A (j : ℕ) := nativeMaximumComponentAmplitude
          (domainMeasure n (ball z (quarterRadius R j))) (Q j)
        (∀ j,0 ≤ A j) ∧ A 0 ≤ B ∧ (∀ j,A (j+1) ≤ A j) ∧
          ∀ j,A (j+1) ≤ τ*A j ∨
            (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R (j+1))),
              c*A j ≤ ‖wkpGradientCLM U x‖) := by
  obtain ⟨R0,τ,c,ρ,C,M0,hR0,hR01,hτ,hτ1,hc,hc1,hρ,hρ1,hC,hM0,hSystem⟩ :=
    exists_first_log_uniform_capped_gradient_alternative_data (n := n)
      p B J0 J1 hp hB hJ1 hq2 hq
  refine ⟨R0,τ,c,ρ,C,M0,hR0,hR01,hτ,hτ1,hc,hc1,hρ,hρ1,hC,hM0,?_⟩
  intro Ω hΩ hΩb b hb hbc hb0 hb1 ε L hε hL U hweak hcap z R hR hRR0 hBallΩ
  have hFamily (j : ℕ) :
      ∃ (W : WkpSpaceOn n 2 2 (ball z (quarterRadius R j)))
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞
          (domainMeasure n (ball z (quarterRadius R j)))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM isOpen_ball.measurableSet
            (quarterBall_subset_ambient z hR.le hBallΩ j) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n (ball z (quarterRadius R j))]
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧
        (∀ᵐ x ∂domainMeasure n (ball z (quarterRadius R j)),
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n (ball z (quarterRadius R j))] (fun _ => 0)) ∨
          (0 < ‖Q‖ ∧ NativeAmplitudeOrCollar W Q R0 τ c ∧
            NativeVectorCollarDecay W Q ρ C M0 c)) := by
    letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (quarterRadius R j)) :=
      Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z
        (quarterRadius_pos hR j))
    have hsub := quarterBall_subset_ambient z hR.le hBallΩ j
    exact hSystem hΩ hΩb isBounded_ball.isCompact_closure
      ((quarterBall_closure_subset_initial z hR.le j).trans hBallΩ)
      b hb hbc (fun x hx => hb0 x (hsub hx)) (fun x hx => hb1 x (hsub hx))
      ε L hε hL U hweak (hcap.filter_mono (ae_mono (domainMeasure_le hsub)))
  choose W Q hW hQ hQB hQcap hCase using hFamily
  have hAlt (j : ℕ) : ‖Q j‖=0 ∨ NativeAmplitudeOrCollar (W j) (Q j) R0 τ c := by
    rcases hCase j with hzero | ⟨_,hAlternative,_⟩
    · exact Or.inl hzero.1
    · exact Or.inr hAlternative
  exact ⟨W,Q,hW,hQ,hQB,hQcap,hCase,
    native_nested_gradient_amplitude_recurrence U z hR hRR0 hBallΩ
      W Q hW hQ hQB hAlt⟩

end WeightedCalderon.CriticalRegularity
