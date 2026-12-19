module

public import CappedComponentPositiveCollar
public import CappedSingularPositiveCollar

/-!
# Actual positive component collars for every real p>1

The genuine p>=2 and 1<p<=2 source constructions give one complete
parameter-range theorem. Both branches retain actual source PDE/energy,
real max-component amplitude, explicit sqrt(n) budgets and one threshold
before all epsilon,L,states and radii. No regularity is supplied.
Reuse: preceding independently checked degenerate construction and new
singular primitive proof; assembly by Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
theorem exists_actual_capped_component_positive_collar_all {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p : ℝ) (hp : 1 < p) 
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hk0 : 0 < k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ B0 η0 : ℝ,0 < B0 ∧ 0 < η0 ∧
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
        (0 < ‖Q‖ ∧ ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ 1 → ball z R ⊆ V →
          volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x < k1}) ≤ η0*R^n →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0 ≤ wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x ∧
              k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖)) := by
  by_cases hp2 : 2 ≤ p
  · exact exists_actual_capped_component_positive_collar_of_two_le hΩ hΩb hΩne K hK hKΩ
      p (k0/2) hp2 (half_pos hk0) (by linarith) b hb hbc E0 hE0 hq2 hq
      (by linarith) hkk hk1
  · exact exists_actual_capped_component_positive_collar_of_le_two hΩ hΩb hΩne K hK hKΩ
      p hp (le_of_not_ge hp2) b hb hbc E0 hE0 hq2 hq hk0 hkk hk1


end WeightedCalderon.CriticalRegularity
