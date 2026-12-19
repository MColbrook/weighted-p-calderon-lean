module

public import SobolevCutoffCommutator

/-!
# Uniform scaled cutoff norms and compatibility of actual Sobolev cutoffs

The cutoff norm is derived from its genuine finite L-infinity jet sum.
No multiplier budget is supplied. The same actual pointwise cutoff
commutes with restriction of derivative order and agrees with PDEAtlas's
higherOrderCutoffCLM whenever the order is positive.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev Distributions

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem nativeCompactJetRows_ae (ψ : NativeTest n) (β : List (Fin n)) :
    (testJetTop (asGlobalTest ψ) β : Space n → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β ψ.toFun := by
  simpa only [asGlobalTest] using testJetTop_ae (asGlobalTest ψ) β
theorem nativeCompactMultiplier_lowerOrder {m k : ℕ} (hkm : k ≤ m)
    (ψ : NativeTest n) (U : WkpSpaceOn n m 2 univ) :
    lowerOrderCLM hkm (nativeCompactMultiplier m ψ U) =
      nativeCompactMultiplier k ψ (lowerOrderCLM hkm U) := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  simp only [wkpBaseCoordinateCLM_lowerOrderCLM, nativeCompactMultiplier,
    nativeSobolevMultiplier_base, nativeCoefficientGraph_base]

theorem nativeCompactMultiplier_eq_higherOrderCutoff (μ : Approximation.Mollifier n)
    (k : ℕ) (hk : 0 < k) (ψ : NativeTest n) :
    nativeCompactMultiplier k ψ = higherOrderCutoffCLM hk isOpen_univ ψ := by
  apply ContinuousLinearMap.ext
  intro U
  apply congrFun ((denseRange_nativeCanonicalGraph μ k).equalizer
    (nativeCompactMultiplier k ψ).continuous (higherOrderCutoffCLM hk isOpen_univ ψ).continuous ?_) U
  funext φ
  dsimp only [Function.comp_apply]
  rw [nativeCompactMultiplier_on_test, higherOrderCutoff_nativeCanonical]

theorem nativeFinite_zero_cutoff_eq (μ : Approximation.Mollifier n) (h : ℝ)
    (k : ℕ) (ψ : NativeTest n) :
    nativeSobolevFiniteOperator h k k (fun _t : Unit => ψ.toFun) (fun _ => ψ.contDiff)
      (fun _t β => testJetTop (asGlobalTest ψ) β) (fun _ β => nativeCompactJetRows_ae ψ β)
      (fun _ => []) (fun _ => by simp) = nativeCompactMultiplier k ψ := by
  apply ContinuousLinearMap.ext
  intro U
  apply congrFun ((denseRange_nativeCanonicalGraph μ k).equalizer
    (nativeSobolevFiniteOperator h k k (fun _t : Unit => ψ.toFun) (fun _ => ψ.contDiff)
      (fun _t β => testJetTop (asGlobalTest ψ) β) (fun _ β => nativeCompactJetRows_ae ψ β)
      (fun _ => []) (fun _ => by simp)).continuous
    (nativeCompactMultiplier k ψ).continuous ?_) U
  funext φ
  dsimp only [Function.comp_apply]
  rw [nativeSobolevFiniteOperator_on_test, nativeCompactMultiplier_on_test]
  congr 1
  ext x
  rw [nativeWordOperatorLinear_apply]
  simp only [Fintype.sum_unique, List.length_nil, pow_zero, one_mul, PDE.iteratedPartialDeriv]
  rfl

set_option maxHeartbeats 1500000 in
theorem nativeCompactMultiplier_scaled_norm (μ : Approximation.Mollifier n)
    (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (k : ℕ) (ψ : NativeTest n)
    (U : WkpSpaceOn n k 2 univ) :
    scaledGraphSum h (nativeCompactMultiplier k ψ U) ≤
      (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k *
        compactTopJetSum ψ k * scaledGraphSum h U := by
  have hcap (t : Unit) (β : List (Fin n)) (hβ : β.length ≤ k) :
      h ^ β.length * ‖testJetTop (asGlobalTest ψ) β‖ ≤ compactTopJetSum ψ k := by
    calc
      _ ≤ 1 * ‖testJetTop (asGlobalTest ψ) β‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hh hh1) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using testJetTop_word_norm_le ψ k β hβ
  have hn := native_finite_operator_scaled_norm μ h hh k 0
    (fun _t : Unit => ψ.toFun) (fun _ => ψ.contDiff)
    (fun _t β => testJetTop (asGlobalTest ψ) β) (fun _ β => nativeCompactJetRows_ae ψ β)
    (fun _ => []) (fun _ => by simp) (fun _ => compactTopJetSum ψ k)
    (fun _ => compactTopJetSum_nonneg ψ k) hcap U
  simpa only [Nat.add_zero, nativeFinite_zero_cutoff_eq μ h k ψ, Fintype.sum_unique] using hn


end WeightedCalderon.Friedrichs
