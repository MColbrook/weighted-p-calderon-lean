module

public import ScaledLeibniz

/-!
# Scaled commutators for genuine bounded smooth coefficient jets

The coefficient need not be compactly supported. The displayed A rows are
actual L-infinity representatives of all of its classical derivatives;
the state remains an actual compact smooth test. The exact product rule
is inherited from the rechecked PDEAtlas classical Leibniz proof. The
commutator bound uses only state jets through one lower order.
Author: Codex AI; PDEAtlas Team reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def coefficientProductTest (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (φ : GlobalTest n) : GlobalTest n :=
  ⟨{ toFun := fun x ↦ a x * φ.1.toFun x
     contDiff' := ha.mul φ.1.contDiff
     hasCompactSupport' := φ.1.hasCompactSupport.mul_left
     tsupport_subset' := subset_univ _ }, subset_univ _⟩

theorem testJetLp_coefficient_product_word (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : GlobalTest n) (α : List (Fin n)) :
    testJetLp (coefficientProductTest a ha φ) α =
      ((derivativeSplits α).map fun q ↦ A q.1 • testJetLp φ q.2).sum := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (coefficientProductTest a ha φ) α,
    coe_list_sum_ae (derivativeSplits α) (fun q ↦ A q.1 • testJetLp φ q.2),
    ae_all_iff.2 hA, ae_all_iff.2 (fun γ : List (Fin n) ↦ testJetLp_ae φ γ),
    ae_all_iff.2 (fun q : List (Fin n) × List (Fin n) ↦
      Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A q.1) (testJetLp φ q.2))]
      with x hx hs hjet hu hm
  rw [hx, hs]
  change PDE.iteratedPartialDeriv α (fun y ↦ a y * φ.1.toFun y) x = _
  rw [SobolevSpace.iteratedPartialDeriv_mul_eq_sum_split α a φ.1.toFun ha φ.1.contDiff]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [hm q, Pi.smul_apply', smul_eq_mul, hjet q.1, hu q.2]

theorem testJetLp_coefficient_product_commutator (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : GlobalTest n) (α : List (Fin n)) :
    testJetLp (coefficientProductTest a ha φ) α - A [] • testJetLp φ α =
      (((derivativeSplits α).tail).map fun q ↦ A q.1 • testJetLp φ q.2).sum := by
  have hhead : ([], α) ∈ (derivativeSplits (n := n) α).head? := by
    simp [derivativeSplits_head?]
  have hcons : ([], α) :: (derivativeSplits (n := n) α).tail = derivativeSplits α := List.cons_head?_tail hhead
  rw [testJetLp_coefficient_product_word a ha A hA, ← hcons, List.map_cons, List.sum_cons]
  simp

theorem scaled_coefficient_commutator_bound (h : ℝ) (hh : 0 ≤ h)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : GlobalTest n) (α δ : List (Fin n)) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ β : List (Fin n), β.length ≤ α.length → h ^ β.length * ‖A β‖ ≤ K)
    (hφ : ∀ γ : List (Fin n), γ.length ≤ α.length + δ.length - 1 →
      h ^ γ.length * ‖testJetLp φ γ‖ ≤ M) :
    h ^ (α.length + δ.length) *
      ‖testJetLp (coefficientProductTest a ha (jetTest φ δ)) α - A [] • testJetLp φ (α ++ δ)‖ ≤
        ((derivativeSplits α).tail.length : ℝ) * K * M := by
  rw [← testJetLp_jetTest φ δ α, testJetLp_coefficient_product_commutator a ha A hA]
  have hterms (q : List (Fin n) × List (Fin n)) (hq : q ∈ (derivativeSplits α).tail) :
      h ^ (α.length + δ.length) * ‖A q.1 • testJetLp (jetTest φ δ) q.2‖ ≤ K * M := by
    rw [testJetLp_jetTest]
    have hl := derivativeSplits_length (List.mem_of_mem_tail hq)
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
      _ ≤ K * M := mul_le_mul (hχ q.1 (by omega)) (hφ (q.2 ++ δ) (tail_split_state_order α δ q hq))
        (mul_nonneg (pow_nonneg hh _) (norm_nonneg _)) hK
  exact (scaled_list_sum_norm_bound (derivativeSplits α).tail _ _ (K * M) (pow_nonneg hh _) hterms).trans_eq (by ring)

end WeightedCalderon.Friedrichs
