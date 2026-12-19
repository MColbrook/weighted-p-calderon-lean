module
public import FirstLogCappedPowerGradientRange
public import ContinuousPowerHolder
public import CappedWeightedC1

/-! True first-log UNIFORM interior C1 representative/gradient Holder bound.
The quantitative first-log power ranges give the SAME exponent a and
C*mu/R^a BEFORE ALL coefficient/domain/state/ball/local-amplitude choices.
An individually constructed true capped C1 representative is reused only
qualitatively; its coefficient-dependent auxiliary exponent and constants
do not enter the displayed uniform bound. Its actual energy bound is
constructed as max(0, literal integral), not postulated. No uniform higher
log jet, C1/Holder certificate, or outside-domain coefficient budget.
Attributed adaptation of CapBoundCappedC1HolderRepresentative (Codex AI)
and pinned actual Mathlib/PDEAtlas reconstruction. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

theorem exists_first_log_uniform_capped_C1_holder_representative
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
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R),R ≤ R0 →
      closedBall z R ⊆ Ω →
      ∀ μ : ℝ,0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖ ≤ μ) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Continuous v ∧ Continuous G ∧ ContDiffOn ℝ 1 v (ball z (R/256)) ∧
      v =ᵐ[volume.restrict (ball z (R/256))] wkpBaseCoordinateCLM U ∧
      G =ᵐ[volume.restrict (ball z (R/256))] wkpGradientCLM U ∧
      (∀ x ∈ ball z (R/256),HasFDerivAt v (innerSL ℝ (G x)) x) ∧
      HolderOnWith (Real.toNNReal ((C : ℝ)*μ/R^(a : ℝ))) a
        (fderiv ℝ v) (ball z (R/2048)) := by
  obtain ⟨R0,Cp,a,hR0,hR01,hCp,ha,ha1,hPower⟩ :=
    exists_first_log_uniform_capped_power_gradient_range_local (n := n)
      p B J0 J1 hp hB hJ1 hq2 hq
  let C : ℝ := 2*Cp*(2 : ℝ)^(a : ℝ)*(512 : ℝ)^(a : ℝ)
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨R0,NNReal.mk C hC.le,a,hR0,hR01,(by exact_mod_cast hC),ha,ha1,?_⟩
  intro Ω hΩ hΩb b hb hbc hb0 hb1 ε L hε hε1 hL U hweak hcap z R hR hRR0 hBallΩ μ hμ hLocal
  have hΩne : Ω.Nonempty := ⟨z,hBallΩ (by simpa only [mem_closedBall,dist_self] using hR.le)⟩
  let E0 : ℝ := max 0 (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)
  have hE0 : 0 ≤ E0 := le_max_left _ _
  have henergy : (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 := le_max_right _ _
  have hClose : closure (ball z R)⊆Ω := by
    simpa only [quarterRadius_zero] using
      (quarterBall_closure_subset_initial z hR.le 0).trans hBallΩ
  obtain ⟨β,_hβ,_hβ1,hC1⟩ :=
    exists_actual_weighted_capped_C1_representative (Fact.out : 0<n)
      hΩ hΩb hΩne isOpen_ball isBounded_ball.isCompact_closure hClose
      p ε L hp hε hε1 hL b hb hbc U hweak E0 hE0 henergy
  obtain ⟨v,G,hv,hG,hvC,hva,hGa,hvd,_⟩ := hC1 z R hR (Subset.refl _)
  let Cphys : ℝ := Cp*μ/(R/512)^(a : ℝ)
  have hCphys : 0≤Cphys := by dsimp only [Cphys];positivity
  have hRanges : ∀ w∈ball z ((R/256)/2),∀ r : ℝ,0<r → r≤(R/256)/2 →
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂volume.restrict (ball w r),
        ‖G x-c‖≤Cphys*r^(a : ℝ) := by
    intro w hw r hr hrT
    have hwz : dist w z<R/512 := by
      change dist w z<(R/256)/2 at hw
      linarith only [hw]
    have hClosed : closedBall w (R/32)⊆closedBall z R := by
      intro x hx
      change dist x z≤R
      have hxw : dist x w≤R/32 := hx
      have htri := dist_triangle x w z
      linarith only [hxw,hwz,htri,hR]
    have hSmall : ball w (R/32)⊆ball z R :=
      ball_subset_ball' (by linarith only [hwz,hR])
    have hLocalW : ∀ᵐ x ∂domainMeasure n (ball w (R/32)),‖wkpGradientCLM U x‖≤μ :=
      hLocal.filter_mono (ae_mono (domainMeasure_le hSmall))
    obtain ⟨c,hc⟩ := hPower hΩ hΩb b hb hbc hb0 hb1 ε L hε hL U hweak hcap
      w (R/32) (by positivity) (by linarith only [hRR0,hR]) (hClosed.trans hBallΩ)
      μ hμ hLocalW r hr (by linarith only [hrT])
    have hIn : ball w r⊆ball z (R/256) :=
      ball_subset_ball' (by linarith only [hwz,hrT])
    refine ⟨c,?_⟩
    filter_upwards [hc,hGa.filter_mono (ae_mono (Measure.restrict_mono hIn le_rfl))]
      with x hcx hgx
    rw [hgx]
    exact hcx.trans_eq (by
      rw [show (R/32)/16=R/512 by ring,
        Real.div_rpow hr.le (by positivity : 0≤R/512)]
      dsimp only [Cphys]
      ring)
  obtain ⟨K,hK,hHolder⟩ := continuous_power_ranges_give_actual_holder
    G z (R/256) Cphys a (by positivity) hCphys hG.continuousOn hRanges
  rw [show (R/256)/8=R/2048 by ring] at hHolder
  have hKval : (K : ℝ)=C*μ/R^(a : ℝ) := by
    rw [hK]
    dsimp only [Cphys,C]
    rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ)≤512)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hR (a : ℝ)),
      ne_of_gt (by positivity : 0<(512 : ℝ)^(a : ℝ))]
    <;> ring
  refine ⟨v,G,hv,hG,hvC,hva,hGa,hvd,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hxC : x∈ball z (R/256) := ball_subset_ball (by linarith only [hR]) hx
  have hyC : y∈ball z (R/256) := ball_subset_ball (by linarith only [hR]) hy
  rw [(hvd x hxC).fderiv,(hvd y hyC).fderiv]
  have hInner : ‖innerSL ℝ (G x)-innerSL ℝ (G y)‖=‖G x-G y‖ := by
    rw [←map_sub,innerSL_apply_norm]
  rw [hInner]
  have hBound : ‖G x-G y‖≤(K : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hHolder.dist_le hx hy
  rw [hKval] at hBound
  simpa only [NNReal.coe_mk,Real.coe_toNNReal _ (by positivity : 0≤C*μ/R^(a : ℝ))] using hBound

end WeightedCalderon.CriticalRegularity
