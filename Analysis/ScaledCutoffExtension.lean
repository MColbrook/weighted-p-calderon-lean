module

public import UniformInteriorRegularity
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderExtension

/-!
# Uniform scaled cutoff extension of arbitrary local Sobolev forcing

Every local graph is an actual H^k graph. Its compact cutoff is extended
by the proved weak Leibniz construction. The norm calculation keeps h to
the actual derivative order, so its constant is independent of 0<h<=1.
Author: Codex AI; cutoff extension and weak Leibniz
proofs reused from PDEAtlas Team, Apache-2.0, immutable pin recorded separately.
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

theorem scaled_toReal_list_sum_le {ι : Type*} (L : List ι) (F : ι → ENNReal)
    (a B : ℝ) (ha : 0 ≤ a) (hF : ∀ q ∈ L, a * (F q).toReal ≤ B) :
    a * ((L.map F).sum).toReal ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons q L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ a * ((F q).toReal + ((L.map F).sum).toReal) :=
          mul_le_mul_of_nonneg_left ENNReal.toReal_add_le ha
        _ = a * (F q).toReal + a * ((L.map F).sum).toReal := by ring
        _ ≤ B + (L.length : ℝ) * B := add_le_add (hF q (by simp))
          (ih fun q hq ↦ hF q (by simp [hq]))
        _ = _ := by ring

theorem eLpNorm_local_testJetTop_toReal (ψ : NativeTest n) (β : List (Fin n)) :
    (eLpNorm (PDE.iteratedPartialDeriv β ψ.toFun) ∞ (domainMeasure n Ω)).toReal =
      ‖restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) β)‖ := by
  have he := (restrictDerivLp_apply_ae (subset_univ Ω) (testJetTop (asGlobalTest ψ) β)).trans
    (ae_mono (domainMeasure_le (subset_univ Ω)) (testJetTop_ae (asGlobalTest ψ) β))
  rw [Lp.norm_def, eLpNorm_congr_ae he]
  rfl

theorem scaled_wkpWordRepresentative_norm_le {h : ℝ} (hh : 0 ≤ h)
    (U : WkpSpaceOn n k 2 Ω) (β : List (Fin n)) (hβ : β.length ≤ k) :
    h ^ β.length * (eLpNorm (wkpWordRepresentative U β) 2 (domainMeasure n Ω)).toReal ≤ scaledGraphSum h U := by
  let d := derivIndexOfList β hβ
  have hp : d.toList.Perm β := derivIndexOfList_toList_perm β hβ
  simp only [wkpWordRepresentative, dite_eq_left hβ]
  change h ^ β.length * ‖wkpCoordinateCLM d U‖ ≤ _
  rw [← hp.length_eq]
  exact scaledGraphSum_coordinate_le hh U d

theorem scaled_cutoffLeibnizENormBound (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (U : WkpSpaceOn n k 2 Ω) (ψ : NativeTest n) (α : List (Fin n)) (hα : α.length ≤ k) :
    h ^ α.length * (cutoffLeibnizENormBound U ψ α).toReal ≤
      (2 : ℝ) ^ α.length * compactTopJetSum ψ k * scaledGraphSum h U := by
  let F := fun q : List (Fin n) × List (Fin n) ↦
    eLpNorm (PDE.iteratedPartialDeriv q.1 ψ.toFun) ∞ (domainMeasure n Ω) *
      eLpNorm (wkpWordRepresentative U q.2) 2 (domainMeasure n Ω)
  have hterms (q : List (Fin n) × List (Fin n)) (hq : q ∈ derivativeSplits α) :
      h ^ α.length * (F q).toReal ≤ compactTopJetSum ψ k * scaledGraphSum h U := by
    have hl := derivativeSplits_length hq
    have hq1 : q.1.length ≤ k := by omega
    have hq2 : q.2.length ≤ k := by omega
    have hcoeff : h ^ q.1.length *
        (eLpNorm (PDE.iteratedPartialDeriv q.1 ψ.toFun) ∞ (domainMeasure n Ω)).toReal ≤ compactTopJetSum ψ k := by
      rw [eLpNorm_local_testJetTop_toReal]
      calc
        _ ≤ 1 * ‖restrictDerivLp (subset_univ Ω) (testJetTop (asGlobalTest ψ) q.1)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hh hh1) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact (norm_restrictDerivLp_le (subset_univ Ω) _).trans (testJetTop_word_norm_le ψ k q.1 hq1)
    have hp : h ^ α.length = h ^ q.1.length * h ^ q.2.length := by rw [← pow_add, hl]
    calc
      _ = (h ^ q.1.length *
          (eLpNorm (PDE.iteratedPartialDeriv q.1 ψ.toFun) ∞ (domainMeasure n Ω)).toReal) *
          (h ^ q.2.length * (eLpNorm (wkpWordRepresentative U q.2) 2 (domainMeasure n Ω)).toReal) := by
        dsimp only [F]
        rw [ENNReal.toReal_mul, hp]
        ring
      _ ≤ _ := mul_le_mul hcoeff (scaled_wkpWordRepresentative_norm_le hh U q.2 hq2)
        (mul_nonneg (pow_nonneg hh _) ENNReal.toReal_nonneg) (compactTopJetSum_nonneg _ _)
  change h ^ α.length * ((derivativeSplits α).map F).sum.toReal ≤ _
  exact (scaled_toReal_list_sum_le (derivativeSplits α) F _ _ (pow_nonneg hh _) hterms).trans_eq
    (by rw [length_derivativeSplits]; norm_cast; ring)

set_option maxHeartbeats 1500000 in
theorem scaled_extendByCutoff_le (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) (U : WkpSpaceOn n k 2 Ω) :
    scaledGraphSum h (extendByCutoff hΩ (subset_univ Ω) ψ hψ U) ≤
      cutoffForcingScaledConstant n k ψ * scaledGraphSum h U := by
  have hrow (d : DerivIndex n k) :
      h ^ d.toList.length * ‖wkpCoordinateCLM d (extendByCutoff hΩ (subset_univ Ω) ψ hψ U)‖ ≤
        (2 : ℝ) ^ k * compactTopJetSum ψ k * scaledGraphSum h U := by
    have he := norm_extendByCutoff_coordinate_le hΩ (subset_univ Ω) ψ hψ U d
    calc
      _ ≤ h ^ d.toList.length * (cutoffLeibnizENormBound U ψ d.toList.reverse).toReal :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hh _)
      _ ≤ (2 : ℝ) ^ d.toList.length * compactTopJetSum ψ k * scaledGraphSum h U := by
        simpa only [List.length_reverse] using scaled_cutoffLeibnizENormBound h hh hh1 U ψ
          d.toList.reverse (by simpa only [List.length_reverse] using d.toList_length_le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) d.toList_length_le)
          (compactTopJetSum_nonneg _ _)) (scaledGraphSum_nonneg hh U)
  unfold scaledGraphSum
  calc
    _ ≤ ∑ _d : DerivIndex n k, (2 : ℝ) ^ k * compactTopJetSum ψ k * scaledGraphSum h U :=
      Finset.sum_le_sum fun d _ ↦ hrow d
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cutoffForcingScaledConstant, scaledGraphSum]
      ring

end WeightedCalderon.Friedrichs
