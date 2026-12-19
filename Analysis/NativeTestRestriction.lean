module

public import ScaledOperatorCommutator
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction

/-!
# Actual restricted test jets and H1 integration by parts

Every row is the true restricted L2 class of a genuine smooth compact
jet. The integration-by-parts identity comes from the actual weak graph
of the unknown, and the coefficient product identity uses the proved
classical Leibniz rule. No derivative regularity of an L2 unknown is
assumed here: this lemma is used only after its H1 upgrade is proved.
Author: Codex AI; PDEAtlas/Mathlib reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def domainJetRow (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : List (Fin n)) (φ : NativeTest n) : DerivLp n 2 Ω :=
  restrictDerivLp (subset_univ Ω) (nativeTestJetLinear α φ)

theorem domainJetRow_ae (α : List (Fin n)) (φ : NativeTest n) :
    (domainJetRow Ω α φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      PDE.iteratedPartialDeriv α φ.toFun := by
  apply (restrictDerivLp_apply_ae (subset_univ Ω) (nativeTestJetLinear α φ)).trans
  rw [nativeTestJetLinear_eq]
  exact ae_mono (domainMeasure_le (subset_univ Ω)) (testJetLp_ae (asGlobalTest φ) α)

theorem inner_domainJetRow_eq_integral (w : DerivLp n 2 Ω) (α : List (Fin n)) (φ : NativeTest n) :
    ⟪w, domainJetRow Ω α φ⟫_ℝ =
      ∫ x, w x * PDE.iteratedPartialDeriv α φ.toFun x ∂domainMeasure n Ω := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [domainJetRow_ae (Ω := Ω) α φ] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem derivativeTestLinear_tsupport_subset (α : List (Fin n)) (φ : NativeTest n) :
    tsupport (derivativeTestLinear α φ).toFun ⊆ tsupport φ.toFun := by
  change tsupport (PDE.iteratedPartialDeriv α φ.toFun) ⊆ tsupport φ.toFun
  exact SobolevSpace.tsupport_iteratedPartialDeriv_subset_tsupport α φ.toFun

theorem coefficientMultiplierLinear_tsupport_subset
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (φ : NativeTest n) :
    tsupport (coefficientMultiplierLinear a ha φ).toFun ⊆ tsupport φ.toFun := by
  change closure (Function.support (a * φ.toFun)) ⊆ closure (Function.support φ.toFun)
  exact closure_mono (Function.support_mul_subset_right _ _)

theorem native_H1_test_IBP (u : H¹(Ω)) (i : Fin n) (φ : NativeTest n)
    (hφ : tsupport φ.toFun ⊆ Ω) :
    ⟪wkpBaseCoordinateCLM u, domainJetRow Ω [i] φ⟫_ℝ =
      -⟪wkpCoordinateCLM (singleDerivIndex n i) u, domainJetRow Ω [] φ⟫_ℝ := by
  have hw : HasWeakDerivativeOn (n := n) Ω [i]
      (wkpBaseCoordinateCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      (wkpCoordinateCLM (singleDerivIndex n i) u : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [singleDerivIndex_toList, wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply] using
      u.property (singleDerivIndex n i)
  rw [inner_domainJetRow_eq_integral, inner_domainJetRow_eq_integral]
  simpa only [List.length_singleton, pow_one, neg_one_mul, PDE.iteratedPartialDeriv] using hw φ hφ

theorem domainJetRow_coefficient_base (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : NativeTest n) :
    domainJetRow Ω [] (coefficientMultiplierLinear a ha φ) =
      restrictDerivLp (subset_univ Ω) (A []) • domainJetRow Ω [] φ := by
  have heq := nativeTestJetLinear_coefficient_base a ha A hA φ
  unfold domainJetRow
  rw [heq, restrictDerivLp_lpSMul hΩ]

theorem domainJetRow_coefficient_first (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : NativeTest n) (i : Fin n) :
    domainJetRow Ω [i] (coefficientMultiplierLinear a ha φ) =
      restrictDerivLp (subset_univ Ω) (A []) • domainJetRow Ω [i] φ +
        restrictDerivLp (subset_univ Ω) (A [i]) • domainJetRow Ω [] φ := by
  have heq : nativeTestJetLinear [i] (coefficientMultiplierLinear a ha φ) =
      A [] • nativeTestJetLinear [i] φ + A [i] • nativeTestJetLinear [] φ := by
    rw [nativeTestJetLinear_eq]
    change testJetLp (coefficientProductTest a ha (asGlobalTest φ)) [i] = _
    rw [testJetLp_coefficient_product_word a ha A hA]
    simp only [SobolevSpace.derivativeSplits, List.map_cons, List.map_nil, List.map_append,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, nativeTestJetLinear_eq]
  unfold domainJetRow
  rw [heq, map_add, restrictDerivLp_lpSMul hΩ, restrictDerivLp_lpSMul hΩ]

end WeightedCalderon.Friedrichs
