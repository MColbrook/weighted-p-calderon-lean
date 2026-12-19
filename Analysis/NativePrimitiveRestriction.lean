module

public import NativePrimitiveScaling
public import NativeNegativeRestriction

/-!
# Actual flux-primitive rows and caps survive genuine native restriction

The actual coordinatewise bounded restriction map commutes with every
H1 weak coordinate and actual infinity-times-L2 product. Applying this
real CLM to the true finite row identity proves the restricted row.
The true a.e. base bound also restricts, without a new certificate.
Reuse: pinned native restriction and multiplication CLMs (PDEAtlas).
New explicit primitive interface: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_restrict_H1_coordinate {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (u : WkpSpaceOn n 1 2 Ω) (a : DerivIndex n 1) :
    wkpCoordinateCLM a (restrictCLM hV hsub u)=restrictDerivLp hsub (wkpCoordinateCLM a u) := by
  simp only [wkpCoordinateCLM_apply,restrictCLM_apply_coe,restrictAmbient_apply]

theorem native_restricted_primitive_row {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω)
    (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) :
    ∀ i,(∑ j : Fin n,restrictDerivLp hsub (A i j) •
      wkpCoordinateCLM (singleDerivIndex n j) (restrictCLM hV hsub u))=
      wkpCoordinateCLM (singleDerivIndex n k) (restrictCLM hV hsub (H i))-
        restrictDerivLp hsub β • wkpBaseCoordinateCLM (restrictCLM hV hsub (H i)) := by
  intro i
  have hr := congrArg (restrictDerivLp (p := (2 : ENNReal)) hsub) (hRow i)
  rw [map_sum,map_sub] at hr
  simp only [restrictDerivLp_lpSMul hV hsub] at hr
  simp only [native_restrict_H1_coordinate]
  change _=restrictDerivLp hsub (wkpCoordinateCLM (singleDerivIndex n k) (H i))-
    restrictDerivLp hsub β • restrictDerivLp hsub (wkpBaseCoordinateCLM (H i))
  exact hr

theorem native_restricted_H1_base_bound {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (H : WkpSpaceOn n 1 2 Ω) (C : ℝ)
    (hCap : ∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM H x‖ ≤ C) :
    ∀ᵐ x ∂domainMeasure n V,‖wkpBaseCoordinateCLM (restrictCLM hV hsub H) x‖ ≤ C := by
  filter_upwards [restrictCLM_apply_ae hV hsub H (baseIndex n 1),
    hCap.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hcx
  exact (congrArg norm hx).trans_le hcx


end WeightedCalderon.CriticalRegularity
