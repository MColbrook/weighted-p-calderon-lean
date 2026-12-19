module
public import FirstLogUniformCappedGradientAlternative
public import FirstLogUniformCappedCollarOscillation
public import NativeNestedGradientRecurrence

/-! ONE actual graph carrying the first-log norm alternative and vector-load
collar oscillation. Named propositions abbreviate proved conclusions only.
Base injectivity and actual Lp uniqueness identify witnesses from the same
source H1 state. Constants precede ALL coefficients/domains/caps/states;
no uniform higher coefficient jets, no range certificate, no outside budget.
Attributed reuse of actual native graph/norm uniqueness and the two source
first-log endpoints. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8500000

def NativeVectorCollarDecay {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (W : WkpSpaceOn n 2 2 V)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V))
    (ρ C M k0 : ℝ) : Prop :=
  ∀ s : ℝ,|s| ≤ 1 → ∀ i : Fin n,
    ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → ball z R ⊆ V →
    (∀ᵐ x ∂volume.restrict (ball z R),
      k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖) →
    ∀ j : ℕ,∃ d : ℝ,∀ᵐ x ∂volume.restrict (ball z ((1/4 : ℝ)^j*R)),
      |wkpBaseCoordinateCLM
        ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
          partialDerivCLM i W) x-d| ≤ ρ^j*(1+C*R*M)

theorem exists_first_log_uniform_capped_gradient_alternative_data
    {n : ℕ} [Fact (0 < n)] (p B J0 J1 : ℝ)
    (hp : 1 < p) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ R0 τ c ρ C M : ℝ,
      0 < R0 ∧ R0 ≤ 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 < c ∧ c ≤ 1 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ M ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
      [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (W : WkpSpaceOn n 2 2 V)
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n V] wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧
        (∀ᵐ x ∂domainMeasure n V,
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
          (0 < ‖Q‖ ∧ NativeAmplitudeOrCollar W Q R0 τ c ∧
            NativeVectorCollarDecay W Q ρ C M c)) := by
  obtain ⟨R0,τ,c,hR0,hR01,hτ,hτ1,hc,hc1,hDSystem⟩ :=
    exists_first_log_uniform_capped_gradient_alternative (n := n)
      p B J0 J1 hp hB hJ1 hq2 hq
  obtain ⟨ρ,C,M,hρ,hρ1,hC,hM,hCSystem⟩ :=
    exists_first_log_uniform_capped_collar_oscillation (n := n)
      p c B J0 J1 hp hc hc1 hB hJ1 hq2 hq (le_refl c)
  refine ⟨R0,τ,c,ρ,C,M,hR0,hR01,hτ,hτ1,hc,hc1,hρ,hρ1,hC,hM,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase⟩ :=
    hDSystem hΩ hΩb hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hCase with hzero | ⟨hμ,hAlternative⟩
  · exact Or.inl hzero
  obtain ⟨Z,S,hZ,hS,_,_,hCcase⟩ :=
    hCSystem hΩ hΩb hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  obtain ⟨hWZ,hQS⟩ := native_actual_localized_gradient_system_unique hV.isOpen
    (subset_closure.trans hVΩ) U W Z hW hZ Q S hQ hS
  subst Z
  subst S
  rcases hCcase with hzero | ⟨_,hDecay⟩
  · exact False.elim ((ne_of_gt hμ) hzero.1)
  refine Or.inr ⟨hμ,?_,hDecay⟩
  intro z R hR hRR0 hz
  rcases hAlternative z R hR hRR0 hz with hfloor | hdrop
  · apply Or.inl
    filter_upwards [hfloor] with x hx
    exact (mul_le_mul_of_nonneg_left
      (native_maximum_component_amplitude_le_vector (domainMeasure n V) Q)
      hc.le).trans hx
  · exact Or.inr hdrop

end WeightedCalderon.CriticalRegularity
