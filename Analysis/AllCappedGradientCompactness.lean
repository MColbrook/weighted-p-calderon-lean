module

public import AllCappedUniformC1Representatives
public import GradientWindowCompactness

/-!
# Actual compact uniform gradient subsequences from the capped weak PDE

Every source family member is an actual weighted capped H1 weak solution
with the genuine shared energy budget. The true source C1 construction
and shared-window modulus derive equicontinuity; the actual Moser cap and
open-positive-measure uniqueness derive pointwise boundedness. The
bounded continuous functions are actual restrictions of these genuine
gradient representatives. Arzela-Ascoli then constructs a strictly
increasing uniformly convergent subsequence. No gradient, continuity,
bound, compactness or modulus certificate is a source premise.
This concerns capped families; identification with the original solution
is the separate subsequent step. Author: Codex AI. This all-p extension reuses the full
preceding p>=2 proof body, with its source construction replaced by the
actual all-p singular/degenerate primitive positivity theorem.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_actual_capped_uniform_gradient_subsequence_all {n : ℕ} [Fact (0 < n)]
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
    ∃ R0 B0 : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ 0 < B0 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 → closedBall z R ⊆ K →
      ∀ ε L : ℕ → ℝ,(∀ j,0 < ε j) → (∀ j,ε j ≤ 1) → (∀ j,1 ≤ L j) →
      ∀ U : ℕ → WkpSpaceOn n 1 2 Ω,
      (∀ j,∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) w x ∂domainMeasure n Ω)=0) →
      (∀ j,(∫ x,nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂domainMeasure n Ω) ≤ E0) →
      ∃ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
        (G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (F : ℕ → closedBall z (R/512) →ᵇ EuclideanSpace ℝ (Fin n)),
        (∀ j,Continuous (v j) ∧ Continuous (G j) ∧ ContDiffOn ℝ 1 (v j) (ball z (R/256)) ∧
          v j =ᵐ[volume.restrict (ball z (R/256))] wkpBaseCoordinateCLM (U j) ∧
          G j =ᵐ[volume.restrict (ball z (R/256))] wkpGradientCLM (U j) ∧
          (∀ x ∈ ball z (R/256),HasFDerivAt (v j) (innerSL ℝ (G j x)) x)) ∧
        (∀ (j : ℕ) (x : closedBall z (R/512)),F j x=G j x) ∧
        (∀ (j : ℕ) (x : closedBall z (R/512)),‖F j x‖ ≤ B0) ∧
        ∃ (H : closedBall z (R/512) →ᵇ EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 H) := by
  obtain ⟨R0,hR0,hR01,J,hRep⟩ := exists_actual_capped_uniform_C1_gradient_representatives_all
    hΩ hΩb hΩne K hK hKΩ p θ hp hθ hθ1 b hb hbc E0 hE0 hq2 hq hθk hkk hk1
  obtain ⟨B0,hB0,hBudget⟩ := exists_uniform_capped_gradient_budget_on_compact (Fact.out : 0 < n)
    hΩ hΩb hΩne p hp b hb hbc E0 hE0 K hK hKΩ
  refine ⟨R0,B0,hR0,hR01,hB0,?_⟩
  intro z R hR hRR0 hBallK ε L hε hε1 hL U hweak henergy
  have hEach (j : ℕ) := hRep (ε j) (L j) (hε j) (hε1 j) (hL j) (U j) (hweak j) (henergy j)
    z R hR hRR0 hBallK
  choose v G hv hG hvC hva hGa hvd hModulus using hEach
  let F (j : ℕ) := compactGradientWindowFunction z R (G j) (hG j)
  have hSmallK : ball z (R/256) ⊆ K :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : R/256 ≤ R))).trans hBallK
  have hSmallΩ : ball z (R/256) ⊆ Ω := hSmallK.trans hKΩ
  have hGBound (j : ℕ) : ∀ x ∈ ball z (R/256),‖G j x‖ ≤ B0 := by
    have hcap := hBudget ε L hε hε1 hL U hweak henergy j
    have hAE : ∀ᵐ x ∂volume.restrict (ball z (R/256)),‖G j x-0‖ ≤ B0 := by
      filter_upwards [hGa j,hcap.filter_mono (ae_mono (domainMeasure_le hSmallΩ)),
        ae_restrict_mem isOpen_ball.measurableSet] with x hg hc hx
      simpa only [hg,sub_zero] using hc (hSmallK hx)
    have hpw := continuousOn_ball_norm_bound_of_ae (G j) z (R/256) (hG j).continuousOn 0 B0 hAE
    simpa only [sub_zero] using hpw
  have hInnerBound (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall z (R/512)) :
      ‖G j x‖ ≤ B0 := by
    apply hGBound j x
    change dist x z < R/256
    have hh : dist x z ≤ R/512 := hx
    linarith
  obtain ⟨H,φ,hφ,hConv⟩ := exists_uniform_gradient_window_subsequence K z hR hR0 hBallK
    G hG J hModulus hInnerBound
  refine ⟨v,G,F,?_,fun _ _ => rfl,?_,H,φ,hφ,hConv⟩
  · intro j
    exact ⟨hv j,hG j,hvC j,hva j,hGa j,hvd j⟩
  · intro j x
    exact hInnerBound j x x.property


end WeightedCalderon.CriticalRegularity
