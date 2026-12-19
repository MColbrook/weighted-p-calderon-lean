module

public import NativeClassicalFluxPairing
public import CappedBoundaryBarrierCalculus

/-!
# Actual classical supersolution sign gives genuine H10 test positivity

The true L2 divergence is constructed from the actual C1 flux.  A
nonpositive classical divergence wherever the actual nonnegative test
is positive yields the genuine integral supersolution inequality, by
actual H1/H10 integration by parts.  No supplied weak supersolution or
nonnegative smooth approximation certificate is used.  A specialization
uses the literal canonical weighted capped flux of an actual C2 function.
Author: Codex AI.  Reuse: actual native flux pairing,
PDEAtlas weak derivative/Poincare tools, Mathlib L2 pairing/order calculus.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem actual_classical_flux_nonnegative_H10_pairing
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hF : ContDiff ℝ 1 F)
    (Z : Wkp0SpaceOn n 1 2 Ω)
    (hZ : ∀ᵐ x ∂domainMeasure n Ω,0 ≤ wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x)
    (hSign : ∀ᵐ x ∂domainMeasure n Ω,0 < wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x →
      Profile.euclideanDivergence F x ≤ 0) :
    Integrable (fun x => ⟪F x,wkpGradientCLM (Z : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
      (domainMeasure n Ω) ∧
      0 ≤ (∫ x,⟪F x,wkpGradientCLM (Z : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) := by
  obtain ⟨D,hD,hPair⟩ := exists_actual_L2_divergence_of_contDiff_flux hΩ hΩb F hF
  obtain ⟨hI,hEq⟩ := hPair Z
  refine ⟨hI,?_⟩
  rw [hEq]
  apply neg_nonneg.mpr
  rw [← (real_L2_mul_integral D (baseCoordCLM Z)).2]
  apply integral_nonpos_of_ae
  filter_upwards [hD,hZ,hSign] with x hd hz hs
  by_cases hp : 0 < wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x
  · exact mul_nonpos_of_nonpos_of_nonneg (hd.trans_le (hs hp)) hz
  · have heq : wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x=0 :=
      le_antisymm (le_of_not_gt hp) hz
    change D x*wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x ≤ 0
    rw [heq,mul_zero]

theorem actual_capped_classical_supersolution_H10_pairing
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (v b : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 2 v) (hb : ContDiff ℝ 1 b)
    (Z : Wkp0SpaceOn n 1 2 Ω)
    (hZ : ∀ᵐ x ∂domainMeasure n Ω,0 ≤ wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x)
    (hSign : ∀ᵐ x ∂domainMeasure n Ω,0 < wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 Ω) x →
      Profile.euclideanDivergence
        (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x ≤ 0) :
    Integrable (fun x => ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (gradient v x),
      wkpGradientCLM (Z : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      0 ≤ (∫ x,⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (gradient v x),
        wkpGradientCLM (Z : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) := by
  have hJ : ContDiff ℝ 1 (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)
  exact actual_classical_flux_nonnegative_H10_pairing hΩ hΩb _
    (hb.exp.smul (hJ.comp (gradient_contDiff_one_of_two v hv))) Z hZ hSign

end WeightedCalderon.CriticalRegularity
