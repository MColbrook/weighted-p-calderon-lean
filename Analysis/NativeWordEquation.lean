module

public import NativeCompactEquation
public import NativeFullLinearOperator

/-!
# The actual source word operator and its native compact-state equation

The full source index uses zero, first and second derivative terms. Its
true base row equals the literal nondivergence expression, and every
actual smooth compact state satisfies the corresponding native weak
problem. No test-state equation is an assumption.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem nativeWordOperator_base {ι : Type*} [Fintype ι]
    (h : ℝ) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (φ : NativeTest n) :
    nativeTestJetLinear [] (nativeWordOperatorLinear h F hF δ φ) =
      ∑ t, h ^ (δ t).length • (J t [] • nativeTestJetLinear (δ t) φ) := by
  unfold nativeWordOperatorLinear
  rw [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [LinearMap.smul_apply, map_smul, LinearMap.comp_apply,
    nativeTestJetLinear_coefficient_base (F t) (hF t) (J t) (hJ t),
    nativeTestJetLinear_derivative, List.nil_append]

theorem domainJet_fullWord_base (hΩ : MeasurableSet Ω)
    (h : ℝ) (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t)) (φ : NativeTest n) :
    domainJetRow Ω [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ) =
      nativeNondivergenceRow h (fun i j ↦ J (.inr (.inr (i,j))))
        (fun j ↦ J (.inr (.inl j))) (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ := by
  unfold domainJetRow
  rw [nativeWordOperator_base h F hF J hJ fullLinearDerivativeWord φ, map_sum]
  simp only [map_smul, restrictDerivLp_lpSMul hΩ, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type, fullLinearDerivativeWord,
    List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd,
    pow_zero, pow_one, one_smul, nativeNondivergenceRow, domainJetRow,
    Finset.smul_sum]
  abel

theorem native_fullWord_compact_fullWeak (hΩ : IsOpen Ω)
    (h : ℝ) (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t)) (φ : NativeTest n) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (J (.inr (.inr (i,j))) []))
      (nativeDivergenceDrift (Ω := Ω) h (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))))
      (-restrictDerivLp (subset_univ Ω) (J (.inl ()) []))
      (-domainJetRow Ω [] (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ))
      (nativeTestH1 Ω φ) := by
  rw [domainJet_fullWord_base hΩ.measurableSet h F hF J hJ]
  exact native_compact_fullWeak hΩ h (fun i j ↦ F (.inr (.inr (i,j))))
    (fun i j ↦ hF _) (fun i j ↦ J (.inr (.inr (i,j)))) (fun i j ↦ hJ _)
    (fun j ↦ J (.inr (.inl j))) (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ

end WeightedCalderon.Friedrichs
