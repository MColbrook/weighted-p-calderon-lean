module

public import NativeScaledH1Cutoff

/-!
# Actual localized high Sobolev graphs retain the original L2 norm bound

A high graph reconstructed by local regularity has exactly the same base
class as the proved H10 cutoff/zero-extension construction. Its base norm
therefore uses only the actual original L2 state and fixed cutoff, with
no derivative bound or coefficient-dependent regularity constant.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem nativeGlobalH1Cutoff_base_ae (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (u : H¹(Ω)) :
    baseRepresentative (nativeGlobalH1Cutoff hΩ ψ hψ u) =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * baseRepresentative u x) := by
  have hlocal : ((testFunctionLpTop (n := n) (Ω := Ω) ψ • wkpBaseCoordinateCLM u : DerivLp n 2 Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x ↦ ψ.toFun x * baseRepresentative u x) := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testFunctionLpTop (n := n) (Ω := Ω) ψ)
      (wkpBaseCoordinateCLM u), testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ψ] with x hx hy
    rw [hx]
    simp only [Pi.smul_apply', smul_eq_mul, hy]
    rfl
  have hg : ∀ᵐ x ∂domainMeasure n univ, x ∈ Ω →
      (testFunctionLpTop (n := n) (Ω := Ω) ψ • wkpBaseCoordinateCLM u : DerivLp n 2 Ω) x =
        ψ.toFun x * baseRepresentative u x := by
    simpa only [domainMeasure, Measure.restrict_univ] using (ae_restrict_iff' hΩ.measurableSet).mp hlocal
  change (wkpBaseCoordinateCLM (nativeGlobalH1Cutoff hΩ ψ hψ u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
  rw [nativeGlobalH1Cutoff_base]
  filter_upwards [Extension.Lp.zeroExtendLp_apply_ae hΩ.measurableSet
    (testFunctionLpTop (n := n) (Ω := Ω) ψ • wkpBaseCoordinateCLM u : DerivLp n 2 Ω), hg] with x hx hy
  rw [hx, Extension.Lp.extensionByZero]
  by_cases hxΩ : x ∈ Ω
  · rw [indicator_of_mem hxΩ]
    exact hy hxΩ
  · rw [indicator_of_notMem hxΩ]
    have hzero : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxΩ (hψ ht))
    rw [hzero, zero_mul]

theorem native_high_cutoff_base_norm (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (u : H¹(Ω)) (U : WkpSpaceOn n m 2 univ)
    (hU : baseRepresentative U =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * baseRepresentative u x)) :
    ‖wkpBaseCoordinateCLM U‖ ≤ ‖testFunctionLpTop (n := n) (Ω := Ω) ψ‖ * ‖wkpBaseCoordinateCLM u‖ := by
  have heq : wkpBaseCoordinateCLM U = wkpBaseCoordinateCLM (nativeGlobalH1Cutoff hΩ ψ hψ u) :=
    Lp.ext (hU.trans (nativeGlobalH1Cutoff_base_ae hΩ ψ hψ u).symm)
  rw [heq, nativeGlobalH1Cutoff_base, Extension.Lp.norm_zeroExtendLp]
  exact Lp.norm_smul_le _ _

end WeightedCalderon.Friedrichs
