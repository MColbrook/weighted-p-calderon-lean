module

public import SobolevCutoffNorm
public import NativeForcingUnique

/-!
# Actual cutoff locality on whole-space Sobolev graphs

Only the actual base function on the support of the fixed cutoff matters.
Weak derivative uniqueness upgrades the base equality to equality of all
Sobolev rows. This connects the true local forcing with the global cutoff
commutator equation without assuming a forcing-identification field.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n k : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem nativeCompactMultiplier_base_ae (ψ : NativeTest n) (U : WkpSpaceOn n k 2 univ) :
    baseRepresentative (nativeCompactMultiplier k ψ U) =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * baseRepresentative U x) := by
  have heq : wkpBaseCoordinateCLM (nativeCompactMultiplier k ψ U) =
      testJetTop (asGlobalTest ψ) [] • wkpBaseCoordinateCLM U := by
    rw [nativeCompactMultiplier, nativeSobolevMultiplier_base, nativeCoefficientGraph_base]
  change (wkpBaseCoordinateCLM (nativeCompactMultiplier k ψ U) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
  rw [heq]
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop (asGlobalTest ψ) []) (wkpBaseCoordinateCLM U),
    testJetTop_ae (asGlobalTest ψ) []] with x hx hy
  rw [hx]
  simp only [Pi.smul_apply', smul_eq_mul, hy, PDE.iteratedPartialDeriv]
  rfl

theorem nativeCompactMultiplier_eq_of_base_ae_on
    (hN : MeasurableSet N) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ N)
    (U V : WkpSpaceOn n k 2 univ)
    (hbase : baseRepresentative U =ᵐ[domainMeasure n N] baseRepresentative V) :
    nativeCompactMultiplier k ψ U = nativeCompactMultiplier k ψ V := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  have hg : ∀ᵐ x ∂domainMeasure n univ, x ∈ N → baseRepresentative U x = baseRepresentative V x := by
    simpa only [domainMeasure, Measure.restrict_univ] using (ae_restrict_iff' hN).mp hbase
  filter_upwards [nativeCompactMultiplier_base_ae ψ U, nativeCompactMultiplier_base_ae ψ V, hg] with x hx hy hz
  change baseRepresentative (nativeCompactMultiplier k ψ U) x = baseRepresentative (nativeCompactMultiplier k ψ V) x
  rw [hx, hy]
  by_cases hxN : x ∈ N
  · rw [hz hxN]
  · have hzero : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxN (hψ ht))
    rw [hzero, zero_mul, zero_mul]

theorem nativeCompactMultiplier_nested_eq
    (hN : MeasurableSet N) (ψ θ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ N)
    (hθ : ∀ x ∈ N, θ.toFun x = 1) (U : WkpSpaceOn n k 2 univ) :
    nativeCompactMultiplier k ψ (nativeCompactMultiplier k θ U) = nativeCompactMultiplier k ψ U := by
  apply nativeCompactMultiplier_eq_of_base_ae_on hN ψ hψ
  have hlocal := ae_mono (domainMeasure_le (subset_univ N)) (nativeCompactMultiplier_base_ae θ U)
  filter_upwards [hlocal, ae_restrict_mem hN] with x hx hxN
  rw [hx, hθ x hxN, one_mul]

theorem forcing_restrict_eq_of_same_base
    (hN : IsOpen N)
    (a : Fin n → Fin n → DerivLp n ∞ univ)
    (b : Fin n → DerivLp n ∞ univ) (c : DerivLp n ∞ univ)
    (f : DerivLp n 2 univ) (g : DerivLp n 2 N)
    (U : H¹(ℝ^n)) (u : H¹(N))
    (hU : IsInteriorWeakFullDivergenceSolution a b c f U)
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ restrictDerivLp (subset_univ N) (a i j))
      (fun j ↦ restrictDerivLp (subset_univ N) (b j))
      (restrictDerivLp (subset_univ N) c) g u)
    (hbase : baseRepresentative U =ᵐ[domainMeasure n N] baseRepresentative u) :
    restrictDerivLp (subset_univ N) f = g := by
  have hrestr := hU.restrict hN (subset_univ N)
  apply native_forcing_unique_of_base_ae hN _ _ _ _ _ _ _ hrestr hu
  have hr := restrictCLM_apply_ae hN.measurableSet (subset_univ N) U (baseIndex n 1)
  exact hr.trans hbase

end WeightedCalderon.Friedrichs
