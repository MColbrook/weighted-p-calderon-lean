module

public import ScaledCutoffExtension

/-!
# Uniform scaled product by an actual compact smooth function on a local graph

The multiplier support need not lie inside the domain. The local weak
Leibniz construction acts within the domain, including order zero, and
proves the full scaled product bound without a boundary extension.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff

variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_local_cutoff_product_scaled (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ψ : NativeTest n) (F : WkpSpaceOn n k 2 Ω) :
    ∃ G : WkpSpaceOn n k 2 Ω,
      baseRepresentative G =ᵐ[domainMeasure n Ω] (fun x ↦ ψ.toFun x * baseRepresentative F x) ∧
      scaledGraphSum h G ≤ cutoffForcingScaledConstant n k ψ * scaledGraphSum h F := by
  have hex : ∀ F : WkpSpaceOn n k 2 Ω, ∃ G : WkpSpaceOn n k 2 Ω,
      baseRepresentative G =ᵐ[domainMeasure n Ω] (fun x ↦ ψ.toFun x * baseRepresentative F x) ∧
      ∀ d : DerivIndex n k, (wkpCoordinateCLM d G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        weakLeibnizExpansion ψ.toFun (wkpWordRepresentative F) d.toList.reverse := by
    simpa only [baseRepresentative, wkpCoordinateCLM_apply] using
      (exists_wkpSpaceOn_mul_testFunction_sameDomain_with_rows
        (n := n) (k := k) (p := (2 : ENNReal)) (V := Ω) ψ)
  obtain ⟨G, hG, hrows⟩ := hex F
  refine ⟨G, hG, ?_⟩
  have hrow (d : DerivIndex n k) :
      h ^ d.toList.length * ‖wkpCoordinateCLM d G‖ ≤
        (2 : ℝ) ^ k * compactTopJetSum ψ k * scaledGraphSum h F := by
    have hdlen : d.toList.reverse.length ≤ k := by simpa only [List.length_reverse] using d.toList_length_le
    have he : ‖wkpCoordinateCLM d G‖ ≤ (cutoffLeibnizENormBound F ψ d.toList.reverse).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hrows d)]
      exact ENNReal.toReal_mono (cutoffLeibnizENormBound_ne_top F ψ _ hdlen)
        (eLpNorm_weakLeibnizExpansion_le F ψ _ hdlen)
    calc
      _ ≤ h ^ d.toList.length * (cutoffLeibnizENormBound F ψ d.toList.reverse).toReal :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hh _)
      _ ≤ (2 : ℝ) ^ d.toList.length * compactTopJetSum ψ k * scaledGraphSum h F := by
        simpa only [List.length_reverse] using scaled_cutoffLeibnizENormBound h hh hh1 F ψ d.toList.reverse hdlen
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) d.toList_length_le)
          (compactTopJetSum_nonneg _ _)) (scaledGraphSum_nonneg hh F)
  unfold scaledGraphSum
  calc
    _ ≤ ∑ _d : DerivIndex n k, (2 : ℝ) ^ k * compactTopJetSum ψ k * scaledGraphSum h F :=
      Finset.sum_le_sum fun d _ ↦ hrow d
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cutoffForcingScaledConstant, scaledGraphSum]
      ring

def localTestMultiplier (ψ : NativeTest n) (u : DerivLp n 2 Ω) : DerivLp n 2 Ω :=
  restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) []) • u

theorem localTestMultiplier_ae (ψ : NativeTest n) (u : DerivLp n 2 Ω) :
    (localTestMultiplier ψ u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x ↦ ψ.toFun x * u x) := by
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) [])) u,
    restrictDerivLp_apply_ae (subset_univ Ω) (testJetTop (asGlobalTest ψ) []),
    ae_mono (domainMeasure_le (subset_univ Ω)) (testJetTop_ae (asGlobalTest ψ) [])] with x hm hr hj
  change (restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) []) • u : DerivLp n 2 Ω) x = _
  rw [hm]
  change restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) []) x * u x = _
  rw [hr, hj]
  rfl

theorem norm_localTestMultiplier_le (ψ : NativeTest n) (u : DerivLp n 2 Ω) :
    ‖localTestMultiplier ψ u‖ ≤ ‖testJetTop (asGlobalTest ψ) []‖ * ‖u‖ :=
  (Lp.norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
    (norm_restrictDerivLp_le (subset_univ Ω) _) (norm_nonneg _))

end WeightedCalderon.Friedrichs
