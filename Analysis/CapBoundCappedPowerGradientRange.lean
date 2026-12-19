module

public import CapBoundAllCappedGeometricGradientRange
public import GeometricVectorPowerRange
public import NativeGradientVectorRange
public import NativeSmallAmplitudeGradient
public import QuarterBallRangeGeometry

/-! Actual cap-bounded interior power range, proportional to local amplitude.
Attributed geometric/power conversion proofs are reused. Codex AI.
All coefficient constants and the positive exponent precede all source states,
balls and local amplitudes. No continuous gradient or Holder premise. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_cap_bounded_capped_power_gradient_range_local {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 < 1) :
    ∃ (R0 C : ℝ) (a : ℝ≥0),0<R0 ∧ R0≤1 ∧ 0<C ∧ 0<a ∧ a<1 ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
          ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0<R → R≤R0 →
      closedBall z R⊆Ω → ∀ μ : ℝ,0<μ →
      (∀ᵐ x ∂domainMeasure n (ball z R),‖wkpGradientCLM U x‖≤μ) →
      ∀ r : ℝ,0<r → r≤R/16 →
      ∃ c : EuclideanSpace ℝ (Fin n),∀ᵐ x ∂domainMeasure n (ball z r),
        ‖wkpGradientCLM U x-c‖≤C*(r/(R/16))^(a : ℝ)*μ := by
  obtain ⟨R0,D,t,hR0,hR01,hD,ht0,ht1,hGeometric⟩ :=
    exists_cap_bounded_capped_geometric_gradient_range_local hΩ hΩb hΩne
      p θ hp hθ hθ1 b hb hbc Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1
  obtain ⟨a,C,ha,ha1,hC,hPower⟩ := exists_vector_power_range_of_geometric_range
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (F := EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ)<1/16) (by norm_num : (1/16 : ℝ)<1) ht0 ht1
  refine ⟨R0,C*D,a,hR0,hR01,mul_pos hC hD,ha,ha1,?_⟩
  intro ε L hε hε1 hL U hweak henergy hcapN z R hR hRR0 hBallΩ μ hμ hLocal r hr hrR
  have hRanges (j : ℕ) : ∃ c : EuclideanSpace ℝ (Fin n),
      ∀ᵐ x ∂volume.restrict (ball z ((1/16 : ℝ)^j*(R/16))),
        ‖wkpGradientCLM U x-c‖≤t^j*(D*μ) := by
    obtain ⟨c,hc⟩ := hGeometric j ε L hε hε1 hL U hweak henergy hcapN
      z R hR hRR0 hBallΩ μ hμ hLocal
    rw [quarterRadius_two_scales] at hc
    exact ⟨c,hc.mono (fun _ hx => hx.trans_eq (by ring))⟩
  obtain ⟨c,hc⟩ := hPower (wkpGradientCLM U) z (R/16) (by positivity)
    (D*μ) (mul_pos hD hμ) hRanges r hr hrR
  exact ⟨c,hc.mono (fun _ hx => hx.trans_eq (by ring))⟩

end WeightedCalderon.CriticalRegularity
