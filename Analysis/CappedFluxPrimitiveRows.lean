module

public import CappedFluxPrimitiveBound
public import CappedNormalizedMatrix

/-!
# Actual native normalized coefficient rows equal derivatives of flux primitives

The actual H1 primitive is constructed by the true capped chain rule.
The literal finite Jacobian identity and native gradient coordinates
identify each normalized coefficient-row action with a first weak
derivative of that primitive minus its actual logarithmic drift.
The coefficient hypothesis is only its displayed genuine Jacobian
representative, as supplied by the existing source coefficient
construction; no derivative, estimate or primitive certificate is assumed.
Reuse: PDEAtlas finite Jacobian multiplication. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_normalized_H1_flux_primitive_rows {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p μ ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) :
    ∃ H : Fin n → WkpSpaceOn n 1 2 Ω,
      (∀ j,(wkpBaseCoordinateCLM (H j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => Real.exp (b x)*
          (cappedScaleNormalizedFlux p μ ε L
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) j) ∧
      (∀ i k,∀ᵐ x ∂domainMeasure n Ω,
        (∑ j : Fin n,A i j x*wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) x)=
          wkpCoordinateCLM (singleDerivIndex n k) (H i) x-
            PDE.partialDeriv k b x*wkpBaseCoordinateCLM (H i) x) := by
  obtain ⟨H,hBase,hD⟩ := exists_actual_capped_normalized_H1_flux_primitive
    hΩ hΩb p μ ε L hp hε hL b hb hbc W
  refine ⟨H,hBase,?_⟩
  intro i k
  filter_upwards [hD i k,ae_all_iff.mpr (hA i),wkpGradientCLM_apply_ae (partialDerivCLM k W)]
    with x hxD hxA hxGrad
  have hd := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hsum := PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul hd.differentiableAt
    (wkpGradientCLM (partialDerivCLM k W) x) i
  have hrow : (∑ j : Fin n,A i j x*wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) x)=
      Real.exp (b x)*(((ε+μ^2)^((p-2)/2))⁻¹*
        fderiv ℝ (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM k W) x) i) := by
    rw [← hsum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hgj : wkpGradientCLM (partialDerivCLM k W) x j=
        wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) x := hxGrad j
    rw [hxA j,jacobianMatrix_cappedScaleNormalizedFlux p μ ε L hε hL,← hgj]
    ring
  rw [hrow,hxD]
  ring


end WeightedCalderon.CriticalRegularity
