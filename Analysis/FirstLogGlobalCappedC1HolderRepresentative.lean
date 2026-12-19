module
public import FirstLogCappedC1HolderRepresentative
public import LocalC1RepresentativeGluing
public import ContinuousBallRange

/-! ONE true global-interior capped scalar/gradient pair with first-log
UNIFORM local Holder constants. Actual local scalar and gradient reps of
the SAME weak graph are glued by open-AE uniqueness and a countable cover.
The resulting v,G are chosen BEFORE every later ball/local amplitude.
No boundary/closure Holder or family limit is claimed here.
Attributed adaptation of ActualCappedInteriorGlobalRepresentative and the
proved actual local gluing; new first-log composition Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

theorem exists_first_log_uniform_global_capped_C1_local_holder_representative
    {n : ℕ} [Fact (0 < n)] (p B J0 J1 : ℝ)
    (hp : 1 < p) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ (R0 : ℝ) (C a : ℝ≥0),0 < R0 ∧ R0 ≤ 1 ∧ 0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ Ω,|b x| ≤ J0) → (∀ x ∈ Ω,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn v Ω ∧ ContinuousOn G Ω ∧ ContDiffOn ℝ 1 v Ω ∧
      v =ᵐ[volume.restrict Ω] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict Ω] wkpGradientCLM U ∧
      (∀ x ∈ Ω,HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      (∀ x ∈ Ω,‖G x‖ ≤ B) ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R),R ≤ R0 →
      closedBall z R ⊆ Ω →
      ∀ μ : ℝ,0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖ ≤ μ) →
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ v) (ball z (R/2048)) := by
  classical
  obtain ⟨R0,C,a,hR0,hR01,hC,ha,ha1,hLocal⟩ :=
    exists_first_log_uniform_capped_C1_holder_representative (n := n)
      p B J0 J1 hp hB hJ1 hq2 hq
  refine ⟨R0,C,a,hR0,hR01,hC,ha,ha1,?_⟩
  intro Ω hΩ hΩb b hb hbc hb0 hb1 ε L hε hε1 hL U hweak hcapN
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
    have hCapLocal : ∀ᵐ y ∂domainMeasure n (ball x R), ‖wkpGradientCLM U y‖ ≤ B+1 := by
      filter_upwards [hcapN.filter_mono
        (ae_mono (domainMeasure_le (ball_subset_closedBall.trans hClosed)))] with y hy
      linarith
    obtain ⟨v,G,hv,hG,hC1,hva,hGa,hD,hHolder⟩ :=
      hLocal hΩ hΩb b hb hbc hb0 hb1 ε L hε hε1 hL U hweak hcapN x R hR (min_le_left _ _) hClosed
        (B+1) (by positivity) hCapLocal
    exact ⟨R/256,v,G,by positivity,hv,hG,hC1,hva,hGa,hD⟩
  obtain ⟨v,G,hv,hG,hC1,hva,hGa,hD⟩ :=
    exists_C1_representative_of_actual_local_C1_representatives Ω hΩ
      (wkpBaseCoordinateCLM U) (wkpGradientCLM U) hLocalC1
  have hGcap : ∀ x ∈ Ω, ‖G x‖ ≤ B := by
    intro x hx
    obtain ⟨r,hr,hroom⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
    have hA : ∀ᵐ y ∂volume.restrict (ball x r), ‖G y-(0 : EuclideanSpace ℝ (Fin n))‖ ≤ B := by
      filter_upwards [hGa.filter_mono (ae_mono (Measure.restrict_mono hroom le_rfl)),
        hcapN.filter_mono (ae_mono (domainMeasure_le hroom))] with y hy hc
      simpa only [hy,sub_zero] using hc
    simpa only [sub_zero] using
      continuousOn_ball_norm_bound_of_ae G x r (hG.mono hroom) 0 B hA x (mem_ball_self hr)
  refine ⟨v,G,hv,hG,hC1,hva,hGa,hD,hGcap,?_⟩
  intro z R hR hRR0 hClosed μ hμ hCapLocal
  obtain ⟨vl,Gl,hvl,hGl,hCl,hvla,hGla,hDl,hHolder⟩ :=
    hLocal hΩ hΩb b hb hbc hb0 hb1 ε L hε hε1 hL U hweak hcapN z R hR hRR0 hClosed μ hμ hCapLocal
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
