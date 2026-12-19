module

public import CappedGradientAlternativeData
public import AllCappedComponentDichotomy
public import CappedCollarOscillation

/-!
# Uniform actual gradient alternative and collar decay on one common graph

The named propositions below merely abbreviate the actual conclusions.
They are proved from the original capped weighted H1 equation and energy;
neither proposition is a source premise or an assumed theorem field.
Native graph base injectivity and actual Lp uniqueness identify all source
witnesses. All radius, contraction and forcing constants precede epsilon/L
and the weak unknown. Original limiting/boundary continuity is separate.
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

theorem exists_actual_capped_uniform_gradient_alternative_data_all {n : ℕ} [Fact (0 < n)]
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
    ∃ B0 R0 τ ρ C B : ℝ,0 < B0 ∧ 0 < R0 ∧ R0 ≤ 1 ∧ k1 < τ ∧ τ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ B ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVK : closure V ⊆ K),
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans (hVK.trans hKΩ)) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ NativeAmplitudeOrCollar W Q R0 τ k0 ∧ NativeCollarDecay W Q ρ C B k0)) := by
  obtain ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,hDSystem⟩ :=
    exists_actual_capped_component_amplitude_or_collar_all hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  obtain ⟨BC,ρ,C,B,hBC,hρ,hρ1,hC,hB,hCSystem⟩ :=
    exists_actual_capped_component_geometric_decay_on_collar hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk.le
  refine ⟨B0,R0,τ,ρ,C,B,hB0,hR0,hR01,hkτ,hτ1,hρ,hρ1,hC,hB,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hDSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,hAlternative⟩
  · exact Or.inl hz
  obtain ⟨Z,S,hZ,hS,_,_,hCcase⟩ := hCSystem V hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨hWZ,hQS⟩ := native_actual_localized_gradient_system_unique hAtlas.isOpen
    (subset_closure.trans (hVK.trans hKΩ)) U W Z hW hZ Q S hQ hS
  subst Z
  subst S
  rcases hCcase with hz | ⟨_,hDecay⟩
  · exact False.elim ((ne_of_gt hμ) hz.1)
  exact Or.inr ⟨hμ,hAlternative,hDecay⟩


end WeightedCalderon.CriticalRegularity
