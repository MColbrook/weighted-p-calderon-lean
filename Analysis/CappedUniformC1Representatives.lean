module

public import CappedUniformGradientRange
public import ContinuousBallRange
public import CappedWeightedC1

/-!
# Actual capped C1 gradient representatives with uniform local modulus, p>=2

The fixed-parameter C1 representative is genuinely reconstructed from
the actual native weak PDE. Its continuity upgrades the separately
proved uniform essential gradient ranges to genuine two-point bounds.
A single quarter-scale index function is chosen before epsilon/L and
the unknown. The same chosen actual representative satisfies every
range target; representatives are not rechosen as the target changes.
This concerns capped states only. Original solution limits and boundary
gradient continuity still require their separate constructions.
Author: Codex AI; reuse the previously checked
weighted native C1 constructor and pinned Mathlib open-measure uniqueness.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_actual_capped_uniform_C1_gradient_representatives {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp2 : 2 ≤ p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ R0 : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ ∃ J : (δ : ℝ) → 0 < δ → ℕ,
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ K →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball z (R/256)) ∧
        v =ᵐ[volume.restrict (ball z (R/256))] wkpBaseCoordinateCLM U ∧
        G =ᵐ[volume.restrict (ball z (R/256))] wkpGradientCLM U ∧
        (∀ x ∈ ball z (R/256),HasFDerivAt v (innerSL ℝ (G x)) x) ∧
        ∀ (w : EuclideanSpace ℝ (Fin n)) (r : ℝ),0 < r → r ≤ R0 → closedBall w r ⊆ K →
          ball w r ⊆ ball z (R/256) → ∀ (δ : ℝ) (hδ : 0 < δ),
          ∀ x ∈ ball w (quarterRadius r (J δ hδ)),∀ y ∈ ball w (quarterRadius r (J δ hδ)),
            ‖G x-G y‖ ≤ δ := by
  obtain ⟨R0,hR0,hR01,hRange⟩ := exists_actual_capped_uniform_gradient_range
    hΩ hΩb hΩne K hK hKΩ p θ hp2 hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  let J (δ : ℝ) (hδ : 0 < δ) : ℕ := Classical.choose (hRange (δ/2) (half_pos hδ))
  refine ⟨R0,hR0,hR01,J,?_⟩
  intro ε L hε hε1 hL U hweak henergy z R hR hRR0 hBallK
  have hVK : closure (ball z R) ⊆ K := by
    simpa only [quarterRadius_zero] using (quarterBall_closure_subset_initial z hR.le 0).trans hBallK
  have hVc : IsCompact (closure (ball z R)) := hK.of_isClosed_subset isClosed_closure hVK
  have hp : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨β,_,_,hC1⟩ := exists_actual_weighted_capped_C1_representative (Fact.out : 0 < n)
    hΩ hΩb hΩne isOpen_ball hVc (hVK.trans hKΩ)
    p ε L hp hε hε1 hL b hb hbc U hweak E0 hE0 henergy
  obtain ⟨v,G,hv,hG,hvC,hva,hGa,hvd,_⟩ := hC1 z R hR (Subset.refl _)
  refine ⟨v,G,hv,hG,hvC,hva,hGa,hvd,?_⟩
  intro w r hr hrR0 hWindowK hInside δ hδ
  obtain ⟨c,hc⟩ := (Classical.choose_spec (hRange (δ/2) (half_pos hδ)))
    ε L hε hε1 hL U hweak henergy w r hr hrR0 hWindowK
  have hToC1 : ball w (quarterRadius r (J δ hδ)) ⊆ ball z (R/256) :=
    (ball_subset_ball (quarterRadius_le hr.le _)).trans hInside
  have hAE : ∀ᵐ x ∂volume.restrict (ball w (quarterRadius r (J δ hδ))),‖G x-c‖ ≤ δ/2 := by
    filter_upwards [hGa.filter_mono (ae_mono (Measure.restrict_mono hToC1 le_rfl)),hc] with x hg hx
    rwa [hg]
  have hosc := continuousOn_ball_oscillation_of_ae_range G w
    (quarterRadius r (J δ hδ)) hG.continuousOn c (δ/2) hAE
  simpa only [show (2 : ℝ)*(δ/2)=δ by ring] using hosc

end WeightedCalderon.CriticalRegularity
