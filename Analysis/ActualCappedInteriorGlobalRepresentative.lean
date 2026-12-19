module

public import CapBoundCappedC1HolderRepresentative
public import LocalC1RepresentativeGluing
public import ContinuousBallRange

/-! ONE actual capped scalar C1 representative and ONE continuous weak-gradient
representative on the ENTIRE open domain, with the same PDE-derived normalized
Holder estimate on EVERY interior ball and every true local amplitude.
Only actual local C1 representatives are constructed from the weak PDE;
their real AE overlap uniqueness glues one pair before all later balls.
No boundary regularity or extension is claimed. Codex AI. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_actual_global_capped_C1_uniform_local_holder_representative {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ (R0 : ℝ) (C a : ℝ≥0),0<R0 ∧ R0≤1 ∧ 0<C ∧ 0<a ∧ a<1 ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn v Ω ∧ ContinuousOn G Ω ∧ ContDiffOn ℝ 1 v Ω ∧
      v =ᵐ[volume.restrict Ω] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict Ω] wkpGradientCLM U ∧
      (∀ x ∈ Ω, HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      (∀ x ∈ Ω, ‖G x‖ ≤ Ncap) ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R), R ≤ R0 →
      closedBall z R ⊆ Ω → ∀ μ : ℝ, 0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball z R), ‖wkpGradientCLM U x‖ ≤ μ) →
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ v) (ball z (R/2048)) := by
  classical
  obtain ⟨R0,C,a,hR0,hR01,hC,ha,ha1,hLocal⟩ :=
    exists_cap_bounded_capped_C1_holder_representative hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1
  refine ⟨R0,C,a,hR0,hR01,hC,ha,ha1,?_⟩
  intro ε L hε hε1 hL U hweak henergy hcapN
  have hLocalC1 : ∀ x ∈ Ω, ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < r ∧ Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball x r) ∧
      v =ᵐ[volume.restrict (ball x r)] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict (ball x r)] wkpGradientCLM U ∧
      ∀ y ∈ ball x r, HasFDerivAt v (innerSL ℝ (G y)) y := by
    intro x hx
    obtain ⟨r,hr,hroom⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
    let R : ℝ := min R0 (r/2)
    have hR : 0 < R := lt_min hR0 (by positivity)
    have hClosed : closedBall x R ⊆ Ω := by
      intro y hy
      apply hroom
      exact lt_of_le_of_lt (mem_closedBall.mp hy)
        ((min_le_right R0 (r/2)).trans_lt (by linarith))
    have hCapLocal : ∀ᵐ y ∂domainMeasure n (ball x R), ‖wkpGradientCLM U y‖ ≤ Ncap+1 := by
      filter_upwards [hcapN.filter_mono
        (ae_mono (domainMeasure_le (ball_subset_closedBall.trans hClosed)))] with y hy
      linarith
    obtain ⟨v,G,hv,hG,hC1,hva,hGa,hD,hHolder⟩ :=
      hLocal ε L hε hε1 hL U hweak henergy hcapN x R hR (min_le_left _ _) hClosed
        (Ncap+1) (by positivity) hCapLocal
    exact ⟨R/256,v,G,by positivity,hv,hG,hC1,hva,hGa,hD⟩
  obtain ⟨v,G,hv,hG,hC1,hva,hGa,hD⟩ :=
    exists_C1_representative_of_actual_local_C1_representatives Ω hΩ
      (wkpBaseCoordinateCLM U) (wkpGradientCLM U) hLocalC1
  have hGcap : ∀ x ∈ Ω, ‖G x‖ ≤ Ncap := by
    intro x hx
    obtain ⟨r,hr,hroom⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
    have hA : ∀ᵐ y ∂volume.restrict (ball x r), ‖G y-(0 : EuclideanSpace ℝ (Fin n))‖ ≤ Ncap := by
      filter_upwards [hGa.filter_mono (ae_mono (Measure.restrict_mono hroom le_rfl)),
        hcapN.filter_mono (ae_mono (domainMeasure_le hroom))] with y hy hc
      simpa only [hy,sub_zero] using hc
    simpa only [sub_zero] using
      continuousOn_ball_norm_bound_of_ae G x r (hG.mono hroom) 0 Ncap hA x (mem_ball_self hr)
  refine ⟨v,G,hv,hG,hC1,hva,hGa,hD,hGcap,?_⟩
  intro z R hR hRR0 hClosed μ hμ hCapLocal
  obtain ⟨vl,Gl,hvl,hGl,hCl,hvla,hGla,hDl,hHolder⟩ :=
    hLocal ε L hε hε1 hL U hweak henergy hcapN z R hR hRR0 hClosed μ hμ hCapLocal
  have hOuter : ball z (R/256) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : R/256 ≤ R))).trans hClosed
  have hEqAE : v =ᵐ[volume.restrict (ball z (R/256))] vl :=
    (hva.filter_mono (ae_mono (Measure.restrict_mono hOuter le_rfl))).trans hvla.symm
  have hEq : EqOn v vl (ball z (R/256)) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hEqAE isOpen_ball
      (hv.mono hOuter) hvl.continuousOn
  have hSmall : ball z (R/2048) ⊆ ball z (R/256) := ball_subset_ball (by linarith)
  have hDeriv : EqOn (fderiv ℝ v) (fderiv ℝ vl) (ball z (R/2048)) := by
    intro x hx
    have he : v =ᶠ[nhds x] vl :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hSmall hx)) (fun y hy => hEq hy)
    exact he.fderiv_eq
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [hDeriv hx,hDeriv hy]
  simpa only [dist_eq_norm] using hHolder.dist_le hx hy

end WeightedCalderon.CriticalRegularity
