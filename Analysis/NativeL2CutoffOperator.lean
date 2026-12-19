module

public import NativeInnerH1
public import Mathlib.MeasureTheory.Function.Holder

/-!
# The actual localized L2 solution operator on whole-space forcing graphs

This bounded linear map is literally a restriction, the original L2
operator, zero extension, and multiplication by the fixed smooth cutoff.
The equality of its output base with later high graphs preserves the
original solution and its linear dependence on the forcing.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Extension.Lp

variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def nativeL2Cutoff (ψ : NativeTest n) : DerivLp n 2 univ →L[ℝ] DerivLp n 2 univ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (domainMeasure n univ) ∞ 2 2 (testJetTop (asGlobalTest ψ) [])

theorem nativeL2Cutoff_apply (ψ : NativeTest n) (u : DerivLp n 2 univ) :
    nativeL2Cutoff ψ u = testJetTop (asGlobalTest ψ) [] • u := by
  unfold nativeL2Cutoff
  apply Lp.ext
  have hh := ContinuousLinearMap.coeFn_holder (r := (2 : ENNReal)) (ContinuousLinearMap.lsmul ℝ ℝ)
    (testJetTop (asGlobalTest ψ) []) u
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [hh, Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop (asGlobalTest ψ) []) u] with x hx hy
  exact hx.trans (by simpa only [ContinuousLinearMap.lsmul_apply, Function.comp_def, Pi.smul_apply', Pi.smul_apply] using hy.symm)

def nativeLocalizedL2Operator (hΩ : MeasurableSet Ω) (ψ : NativeTest n)
    (R : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω) :
    WkpSpaceOn n k 2 univ →L[ℝ] DerivLp n 2 univ :=
  (nativeL2Cutoff ψ).comp ((zeroExtendLp hΩ).comp
    (R.comp ((restrictDerivLp (subset_univ Ω)).comp wkpBaseCoordinateCLM)))

theorem nativeL2Cutoff_zeroExtend_ae (hΩ : MeasurableSet Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (u : DerivLp n 2 Ω) :
    (nativeL2Cutoff ψ (zeroExtendLp hΩ u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * u x) := by
  rw [nativeL2Cutoff_apply]
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop (asGlobalTest ψ) []) (zeroExtendLp hΩ u),
    testJetTop_ae (asGlobalTest ψ) [], zeroExtendLp_apply_ae hΩ u] with x hm hχ hz
  rw [hm]
  change testJetTop (asGlobalTest ψ) [] x * zeroExtendLp hΩ u x = _
  rw [hχ]
  change ψ.toFun x * zeroExtendLp hΩ u x = _
  rw [hz, extensionByZero]
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hzero : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hψ ht))
    rw [hzero, zero_mul, zero_mul]

theorem nativeLocalizedL2Operator_ae (hΩ : MeasurableSet Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (R : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω)
    (G : WkpSpaceOn n k 2 univ) :
    (nativeLocalizedL2Operator hΩ ψ R G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * R (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) x) :=
  nativeL2Cutoff_zeroExtend_ae hΩ ψ hψ _

end WeightedCalderon.Friedrichs
