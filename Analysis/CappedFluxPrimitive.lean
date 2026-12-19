module

public import NativeExponentialSobolev
public import CappedScaleNormalizedFlux

/-!
# Genuine native H1 primitives for the actual normalized weighted flux

Every primitive component is constructed from the true capped H1 flux
chain rule, actual exponential Sobolev multiplication and constant
normalization. Its first weak derivative is the literal normalized
linearized flux plus the true logarithmic drift times the primitive.
The H2 input is a native graph; the source capped-PDE H2 theorem supplies
it in applications. No primitive or weak derivative identity is assumed.
Reuse: pinned PDEAtlas actual weak chain/Leibniz rules. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_normalized_H1_flux_primitive {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p μ ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) :
    ∃ H : Fin n → WkpSpaceOn n 1 2 Ω,
      (∀ j,(wkpBaseCoordinateCLM (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x)*
          (cappedScaleNormalizedFlux p μ ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) j) ∧
      (∀ j k,(wkpCoordinateCLM (singleDerivIndex n k) (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x =>
          Real.exp (b x)*(((ε+μ^2)^((p-2)/2))⁻¹*
            fderiv ℝ (cappedRegularizedFlux p 1 ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
              (wkpGradientCLM (partialDerivCLM k W) x) j)+
          PDE.partialDeriv k b x*wkpBaseCoordinateCLM (H j) x) := by
  obtain ⟨Q,_,hQ,hDQ,_⟩ := exists_capped_H1_flux_and_log_forcing
    hΩ hΩb p ε L hp hε hL b hb hbc W
  let σinv : ℝ := ((ε+μ^2)^((p-2)/2))⁻¹
  let X (j : Fin n) := nativeExponentialState hΩ b hb hbc (Q j)
  let H (j : Fin n) : WkpSpaceOn n 1 2 Ω := σinv • X j
  have hBase (j : Fin n) : (wkpBaseCoordinateCLM (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x)*
        (cappedScaleNormalizedFlux p μ ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) j := by
    filter_upwards [native_state_smul_base_ae (X j) σinv,
      nativeExponentialState_base_ae hΩ b hb hbc (Q j),hQ] with x hx hxExp hxQ
    change wkpBaseCoordinateCLM (H j) x=_ at hx
    rw [hx,hxExp,hxQ j]
    simp only [cappedScaleNormalizedFlux,PiLp.smul_apply,smul_eq_mul]
    ring
  refine ⟨H,hBase,?_⟩
  intro j k
  have hScalar : (wkpCoordinateCLM (singleDerivIndex n k) (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => σinv*wkpCoordinateCLM (singleDerivIndex n k) (X j) x := by
    change (wkpCoordinateCLM (singleDerivIndex n k) (σinv • X j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul σinv (wkpCoordinateCLM (singleDerivIndex n k) (X j))] with x hx
    simpa only [Pi.smul_apply,smul_eq_mul] using hx
  filter_upwards [hScalar,nativeExponentialState_first_ae hΩ b hb hbc (Q j) k,
    hQ,hDQ,hBase j] with x hx hxExp hxQ hxDQ hxBase
  rw [hx,hxExp,hxQ j,hxDQ j k,hxBase]
  simp only [cappedScaleNormalizedFlux,PiLp.smul_apply,smul_eq_mul]
  ring


end WeightedCalderon.CriticalRegularity
