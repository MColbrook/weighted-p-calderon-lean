module

public import TestJetAlgebra

/-!
# Uniform commutator bound for actual finite differential operators

The operator is the literal smooth coefficient differential operator on
actual compact smooth tests. This theorem differentiates that operator,
identifies its genuine commutator, and bounds it by state derivatives of
one order lower than the principal differentiated term. It neither
assumes a commutator estimate nor an elliptic inverse.
Author: Codex AI; exact Leibniz/Sobolev reuse is
attributed in the imported modules to PDEAtlas Team and Mathlib.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem nativeTestJetLinear_coefficient_base
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : NativeTest n) :
    nativeTestJetLinear [] (coefficientMultiplierLinear a ha φ) = A [] • nativeTestJetLinear [] φ := by
  rw [nativeTestJetLinear_eq, nativeTestJetLinear_eq]
  change testJetLp (coefficientProductTest a ha (asGlobalTest φ)) [] = _
  rw [testJetLp_coefficient_product_word a ha A hA]
  simp only [derivativeSplits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

def operatorCommutatorRow {ι : Type*} [Fintype ι] (h : ℝ)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (δ : ι → List (Fin n)) (α : List (Fin n)) (φ : NativeTest n) : L2Row n :=
  nativeTestJetLinear α (nativeWordOperatorLinear h a ha δ φ) -
    nativeTestJetLinear [] (nativeWordOperatorLinear h a ha δ (derivativeTestLinear α φ))

theorem operatorCommutatorRow_eq {ι : Type*} [Fintype ι] (h : ℝ)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i β, (A i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (a i))
    (δ : ι → List (Fin n)) (α : List (Fin n)) (φ : NativeTest n) :
    operatorCommutatorRow h a ha δ α φ =
      ∑ i, h ^ (δ i).length •
        (testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α -
          A i [] • testJetLp (asGlobalTest φ) (α ++ δ i)) := by
  unfold operatorCommutatorRow nativeWordOperatorLinear
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← smul_sub]
  apply congrArg (fun z : L2Row n ↦ h ^ (δ i).length • z)
  apply congrArg₂ (fun x y : L2Row n ↦ x - y)
  · rw [nativeTestJetLinear_eq]
    rfl
  · rw [nativeTestJetLinear_coefficient_base (a i) (ha i) (A i) (hA i),
      nativeTestJetLinear_derivative, nativeTestJetLinear_derivative]
    simp only [List.nil_append]
    rw [nativeTestJetLinear_eq, testJetLp_word_commute]

theorem scaled_operatorCommutator_bound {ι : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 ≤ h)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i β, (A i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β (a i))
    (δ : ι → List (Fin n)) (r : ℕ) (hδ : ∀ i, (δ i).length ≤ r)
    (α : List (Fin n)) (φ : NativeTest n) (K : ι → ℝ) (M : ℝ)
    (hK : ∀ i, 0 ≤ K i) (hM : 0 ≤ M)
    (hcoeff : ∀ i β, β.length ≤ α.length → h ^ β.length * ‖A i β‖ ≤ K i)
    (hstate : ∀ γ : List (Fin n), γ.length ≤ α.length + r - 1 →
      h ^ γ.length * ‖testJetLp (asGlobalTest φ) γ‖ ≤ M) :
    h ^ α.length * ‖operatorCommutatorRow h a ha δ α φ‖ ≤
      ((derivativeSplits α).tail.length : ℝ) * (∑ i, K i) * M := by
  rw [operatorCommutatorRow_eq h a ha A hA δ α φ]
  let C := ((derivativeSplits α).tail.length : ℝ)
  have hterm (i : ι) :
      h ^ α.length * ‖h ^ (δ i).length •
        (testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α -
          A i [] • testJetLp (asGlobalTest φ) (α ++ δ i))‖ ≤ C * K i * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh _)]
    have hb := scaled_coefficient_commutator_bound h hh (a i) (ha i) (A i) (hA i)
      (asGlobalTest φ) α (δ i) (K i) M (hK i) hM (hcoeff i)
      (fun γ hγ ↦ hstate γ (by have hi := hδ i; omega))
    simpa only [pow_add, mul_assoc] using hb
  calc
    _ ≤ h ^ α.length * ∑ i, ‖h ^ (δ i).length •
        (testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α -
          A i [] • testJetLp (asGlobalTest φ) (α ++ δ i))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hh _)
    _ = ∑ i, h ^ α.length * ‖h ^ (δ i).length •
        (testJetLp (coefficientProductTest (a i) (ha i) (jetTest (asGlobalTest φ) (δ i))) α -
          A i [] • testJetLp (asGlobalTest φ) (α ++ δ i))‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i, C * K i * M := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = _ := by simp only [C, Finset.mul_sum, Finset.sum_mul] <;> ring

end WeightedCalderon.Friedrichs
