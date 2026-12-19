module

public import ScaledBallH10

/-! Exact real identities for the actual Haar Jacobian norm factors.
These are kernel-proved identities for arbitrary positive radii and native
exponents, used to retain the correct power of radius in boundary energy.
Author: Codex AI. Reuse: PDEAtlas MeanScaling
(Apache2.0) and Mathlib ENNReal/real-power identities. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

 theorem ball_normFactor_sq_two (n : ℕ) {R : ℝ} (hR : 0<R) :
    (normFactor n R 2)^2=(R^n)⁻¹ := by
  have hc : 0≤(R^n)⁻¹ := inv_nonneg.mpr (pow_nonneg hR.le n)
  simp only [normFactor,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [←Real.rpow_mul_natCast hc]
  norm_num

 theorem ball_normFactor_sq_mul_measure (n : ℕ) {R : ℝ} (hR : 0<R)
    (q : ENNReal) (E : ℝ) (hE : 0≤E) :
    (normFactor n R q)^2*E^(2/q.toReal)=((R^n)⁻¹*E)^(2/q.toReal) := by
  have hc : 0≤(R^n)⁻¹ := inv_nonneg.mpr (pow_nonneg hR.le n)
  simp only [normFactor,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_div,ENNReal.toReal_one]
  rw [←Real.rpow_mul_natCast hc]
  have he : (1/q.toReal)*(2 : ℕ)=2/q.toReal := by ring
  rw [he,Real.mul_rpow hc hE]

end WeightedCalderon.CriticalRegularity
