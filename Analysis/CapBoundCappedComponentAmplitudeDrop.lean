module

public import CapBoundCappedComponentUpperAlternative
public import NativeComponentAmplitudeDrop

/-! Cap-bounded actual interior source adapter. New Codex AI adaptation
with attribution to the complete accepted CappedComponentAmplitudeDrop proof by
Codex AI and its cited Mathlib/PDEAtlas foundations.
The true global gradient cap N is explicit; all constructed constants precede
ALL relatively compact interior subdomains, with no fixed interior compact K.
The actual weak PDE and energy are retained. This is auxiliary quantitative
interior data, not an assumed boundary or normalized Holder conclusion. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_cap_bounded_capped_maximum_component_drop {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (N : ℝ) (hN : 0≤N) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {m k0 : ℝ} (hm : 0 < m) (hθk : θ < k0) (hk01 : k0 < 1) :
    ∃ B0 R0 τ : ℝ,0 < B0 ∧ 0 < R0 ∧ R0 ≤ 1 ∧ k0 < τ ∧ τ < 1 ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤N) →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 →
          ball z (R*2) ⊆ V →
          (∀ i : Fin n,
            m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM
              ((1/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x ≤ k0} ∧
            m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM
              ((-1/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x ≤ k0}) →
          ∃ Qr : Lp (EuclideanSpace ℝ (Fin n)) ∞ (volume.restrict (ball z (R/2))),
            (Qr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (ball z (R/2))] Q ∧
            nativeMaximumComponentAmplitude (volume.restrict (ball z (R/2))) Qr ≤
              τ*nativeMaximumComponentAmplitude (domainMeasure n V) Q)) := by
  obtain ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,hSystem⟩ :=
    exists_cap_bounded_capped_component_upper_alternative hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc N hN E0 hE0 hq2 hq hm hθk hk01
  refine ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,?_⟩
  intro V hAtlas hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,hDrop⟩
  · exact Or.inl hz
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hz : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQzero := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hz
    simpa only [hQzero,norm_zero,lt_self_iff_false] using hμ
  refine Or.inr ⟨hμ,?_⟩
  intro z R hR hRR0 hz hLower
  have hsmallV : ball z (R/2) ⊆ V :=
    (ball_subset_ball (by linarith : R/2 ≤ R*2)).trans hz
  have hν : volume.restrict (ball z (R/2)) ≤ domainMeasure n V := domainMeasure_le hsmallV
  refine ⟨nativeRestrictedVectorClass hν Q,nativeRestrictedVectorClass_ae hν Q,?_⟩
  apply native_maximum_component_drop_of_signed_native_bounds hν W Q hQ hMax
    ((hθ.le.trans hθk.le).trans hkτ.le)
  · intro i
    exact hDrop 1 (by norm_num) i z R hR hRR0 hz (hLower i).1
  · intro i
    exact hDrop (-1) (by norm_num) i z R hR hRR0 hz (hLower i).2


end WeightedCalderon.CriticalRegularity
