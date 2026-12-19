module

public import CappedFluxPrimitiveNativeRows
public import NativeEquationScaling
public import NativeMaximumComponentAmplitude
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Actual primitive point bounds and constant state scaling

A genuine native infinity representative gives its actual a.e. point
bound in terms of its true norm. Real-linear native derivative and
multiplication operators transfer an exact flux-row identity to the
scaled state and scaled H1 primitives. Their true base-coordinate
identities preserve the exact absolute scalar factor in the point cap.
These are proved operations, without an assumed scaled flux identity.
Reuse: pinned Lp norm/representatives and genuine native real CLMs;
maximum-component amplitude is the separately authored root construction.
Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_H1_base_bound_of_LpTop_rep {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (H : WkpSpaceOn n 1 2 Ω) (P : DerivLp n ∞ Ω) {C : ℝ}
    (hRep : (P : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM H)
    (hNorm : ‖P‖ ≤ C) :
    ∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM H x‖ ≤ C := by
  have hnorm : ‖P‖=lpNorm (P : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (domainMeasure n Ω) := by
    rw [Lp.norm_def,toReal_eLpNorm]
  have hPoint : ∀ᵐ x ∂domainMeasure n Ω,‖P x‖ ≤ ‖P‖ := by
    rw [hnorm]
    exact ae_le_lpNorm_exponent_top (Lp.memLp P)
  filter_upwards [hRep,hPoint] with x hx hpx
  rw [← hx]
  exact hpx.trans hNorm

theorem native_primitive_row_state_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (s : ℝ) :
    ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) (s • u))=
      wkpCoordinateCLM (singleDerivIndex n k) (s • H i)-β • wkpBaseCoordinateCLM (s • H i) := by
  intro i
  have hRow' : (∑ j : Fin n,mulLpLeft (A i j) (wkpCoordinateCLM (singleDerivIndex n j) u))=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-mulLpLeft β (wkpBaseCoordinateCLM (H i)) := hRow i
  change (∑ j : Fin n,mulLpLeft (A i j) (wkpCoordinateCLM (singleDerivIndex n j) (s • u)))=
    wkpCoordinateCLM (singleDerivIndex n k) (s • H i)-mulLpLeft β (wkpBaseCoordinateCLM (s • H i))
  simp only [map_smul]
  rw [← Finset.smul_sum,← smul_sub,hRow']

theorem native_H1_scaled_base_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (H : WkpSpaceOn n 1 2 Ω) (s C : ℝ)
    (hCap : ∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM H x‖ ≤ C) :
    ∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (s • H) x‖ ≤ |s| * C := by
  filter_upwards [native_state_smul_base_ae H s,hCap] with x hx hcx
  rw [hx,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hcx (abs_nonneg s)


end WeightedCalderon.CriticalRegularity
