module

public import CapBoundAllCappedPositiveCollar
public import CapBoundCappedComponentAmplitudeDrop
public import NativeGradientSystemUnique

/-! Cap-bounded actual interior source adapter. New Codex AI adaptation
with attribution to the complete accepted AllCappedComponentDichotomy proof by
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

theorem exists_cap_bounded_capped_component_amplitude_or_collar_all {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (N : ℝ) (hN : 0≤N) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ B0 R0 τ : ℝ,0 < B0 ∧ 0 < R0 ∧ R0 ≤ 1 ∧ k1 < τ ∧ τ < 1 ∧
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
          ((∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
              ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖) ∨
          ∃ Qr : Lp (EuclideanSpace ℝ (Fin n)) ∞ (volume.restrict (ball z (R/2))),
            (Qr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (ball z (R/2))] Q ∧
            nativeMaximumComponentAmplitude (volume.restrict (ball z (R/2))) Qr ≤
              τ*nativeMaximumComponentAmplitude (domainMeasure n V) Q))) := by
  obtain ⟨BPos,η,hBPos,hη,hPosSystem⟩ :=
    exists_cap_bounded_capped_component_positive_collar_all hΩ hΩb hΩne
      p hp b hb hbc N hN E0 hE0 hq2 hq (hθ.trans hθk) hkk hk1.le
  obtain ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,hAmpSystem⟩ :=
    exists_cap_bounded_capped_maximum_component_drop hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc N hN E0 hE0 hq2 hq hη (hθk.trans hkk) hk1
  refine ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,?_⟩
  intro V hAtlas hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hAmpSystem V hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨Z,S,hZ,hS,_,_,hPosCase⟩ := hPosSystem V hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨hWZ,hQS⟩ := native_actual_localized_gradient_system_unique hAtlas.isOpen
    (subset_closure.trans hVΩ) U W Z hW hZ Q S hQ hS
  subst Z
  subst S
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,hDrop⟩
  · exact Or.inl hz
  rcases hPosCase with hz | ⟨_,hPos⟩
  · exact False.elim ((ne_of_gt hμ) hz.1)
  refine Or.inr ⟨hμ,?_⟩
  intro z R hR hRR0 hz
  by_cases hSome : ∃ (s : ℝ) (i : Fin n),(s=1 ∨ s= -1) ∧
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM
        ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x < k1}) ≤ η*R^n
  · obtain ⟨s,i,hSign,hSmall⟩ := hSome
    have hs : |s| ≤ 1 := by rcases hSign with rfl | rfl <;> norm_num
    have hball : ball z R ⊆ V := (ball_subset_ball (by linarith : R ≤ R*2)).trans hz
    exact Or.inl ((hPos s hs i z R hR (hRR0.trans hR01) hball hSmall).mono (fun _ hx => hx.2))
  · apply Or.inr
    apply hDrop z R hR hRR0 hz
    intro i
    constructor
    · have hnot : ¬ volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM
          ((1/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x < k1}) ≤ η*R^n :=
        fun h => hSome ⟨1,i,Or.inl rfl,h⟩
      exact (lt_of_not_ge hnot).le.trans (native_strict_sublevel_real_measure_le_closed z R _ k1)
    · have hnot : ¬ volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM
          ((-1/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x < k1}) ≤ η*R^n :=
        fun h => hSome ⟨-1,i,Or.inr rfl,h⟩
      exact (lt_of_not_ge hnot).le.trans (native_strict_sublevel_real_measure_le_closed z R _ k1)


end WeightedCalderon.CriticalRegularity
