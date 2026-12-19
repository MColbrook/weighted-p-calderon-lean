module
public import FirstLogCappedGeometricGradientRange
public import GeometricVectorPowerRange

/-! Uniform actual first-log capped interior power range.
The exact geometric-to-power conversion is reused with attribution from
CapBoundCappedPowerGradientRange and GeometricVectorPowerRange.
Constants precede ALL coefficient/domain/state/ball/local-amplitude choices.
No continuous gradient or Holder premise and no higher log jets. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

theorem exists_first_log_uniform_capped_power_gradient_range_local
    {n : ℕ} [Fact (0 < n)] (p B J0 J1 : ℝ)
    (hp : 1 < p) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ (R0 C : ℝ) (a : ℝ≥0),0 < R0 ∧ R0 ≤ 1 ∧ 0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ Ω,|b x| ≤ J0) → (∀ x ∈ Ω,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖ ≤ B) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
      0 < R → R ≤ R0 → closedBall z R ⊆ Ω →
      ∀ μ : ℝ,0 < μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖ ≤ μ) →
      ∀ r : ℝ,0 < r → r ≤ R/16 →
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z r),
        ‖wkpGradientCLM U x-c‖ ≤ C*(r/(R/16))^(a : ℝ)*μ := by
  obtain ⟨R0,D,t,hR0,hR01,hD,ht0,ht1,hGeometric⟩ :=
    exists_first_log_uniform_capped_geometric_gradient_range_local (n := n)
      p B J0 J1 hp hB hJ1 hq2 hq
  obtain ⟨a,C,ha,ha1,hC,hPower⟩ := exists_vector_power_range_of_geometric_range
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (F := EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ)<1/16) (by norm_num : (1/16 : ℝ)<1) ht0 ht1
  refine ⟨R0,C*D,a,hR0,hR01,mul_pos hC hD,ha,ha1,?_⟩
  intro Ω hΩ hΩb b hb hbc hb0 hb1 ε L hε hL U hweak hcap z R hR hRR0 hBallΩ μ hμ hLocal r hr hrR
  have hRanges (j : ℕ) : ∃ c : EuclideanSpace ℝ (Fin n),
      ∀ᵐ x ∂volume.restrict (ball z ((1/16 : ℝ)^j*(R/16))),
        ‖wkpGradientCLM U x-c‖≤t^j*(D*μ) := by
    obtain ⟨c,hc⟩ := hGeometric j hΩ hΩb b hb hbc hb0 hb1 ε L hε hL U hweak hcap
      z R hR hRR0 hBallΩ μ hμ hLocal
    rw [quarterRadius_two_scales] at hc
    exact ⟨c,hc.mono (fun _ hx => hx.trans_eq (by ring))⟩
  obtain ⟨c,hc⟩ := hPower (wkpGradientCLM U) z (R/16) (by positivity)
    (D*μ) (mul_pos hD hμ) hRanges r hr hrR
  exact ⟨c,hc.mono (fun _ hx => hx.trans_eq (by ring))⟩

end WeightedCalderon.CriticalRegularity
