module

public import TestJetNorms

/-!
# Actual scaled product estimate with all Leibniz terms retained

Every term is the actual L-infinity coefficient jet multiplied by an
actual L2 state jet. This supplies uniform boundedness of finite-word
operators on genuine semiclassical Sobolev row sums.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem scaled_coefficient_product_bound (h : ℝ) (hh : 0 ≤ h)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : GlobalTest n) (α δ : List (Fin n)) (K M : ℝ) (hK : 0 ≤ K)
    (hχ : ∀ β : List (Fin n), β.length ≤ α.length → h ^ β.length * ‖A β‖ ≤ K)
    (hφ : ∀ γ : List (Fin n), γ.length ≤ α.length + δ.length →
      h ^ γ.length * ‖testJetLp φ γ‖ ≤ M) :
    h ^ (α.length + δ.length) *
      ‖testJetLp (coefficientProductTest a ha (jetTest φ δ)) α‖ ≤
        ((derivativeSplits α).length : ℝ) * K * M := by
  rw [testJetLp_coefficient_product_word a ha A hA]
  have hterms (q : List (Fin n) × List (Fin n)) (hq : q ∈ derivativeSplits α) :
      h ^ (α.length + δ.length) * ‖A q.1 • testJetLp (jetTest φ δ) q.2‖ ≤ K * M := by
    rw [testJetLp_jetTest]
    have hl := derivativeSplits_length hq
    have hp : h ^ (α.length + δ.length) = h ^ q.1.length * h ^ (q.2 ++ δ).length := by
      rw [← pow_add]
      congr 1
      simp only [List.length_append]
      omega
    calc
      _ ≤ h ^ (α.length + δ.length) * (‖A q.1‖ * ‖testJetLp φ (q.2 ++ δ)‖) :=
        mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (pow_nonneg hh _)
      _ = (h ^ q.1.length * ‖A q.1‖) *
          (h ^ (q.2 ++ δ).length * ‖testJetLp φ (q.2 ++ δ)‖) := by rw [hp]; ring
      _ ≤ K * M := mul_le_mul (hχ q.1 (by omega)) (hφ (q.2 ++ δ) (by simp only [List.length_append]; omega))
        (mul_nonneg (pow_nonneg hh _) (norm_nonneg _)) hK
  exact (scaled_list_sum_norm_bound (derivativeSplits α) _ _ (K * M) (pow_nonneg hh _) hterms).trans_eq (by ring)

end WeightedCalderon.Friedrichs
