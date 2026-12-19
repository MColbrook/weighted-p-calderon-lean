module

public import NativeSobolevEquation
public import RestrictedDistributional

/-!
# The genuine formal-adjoint expansion before any derivative of the unknown

All derivatives fall on actual compact smooth tests and smooth coefficients.
The original state is only an L2 class. This expansion supplies the literal
integral equation for the proved variable-coefficient Friedrichs H1 upgrade.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem restrictDerivLp_univ_eq {p : ENNReal} [Fact (1 ≤ p)] (u : DerivLp n p univ) :
    restrictDerivLp (subset_univ univ) u = u :=
  Lp.ext (restrictDerivLp_apply_ae (subset_univ univ) u)

theorem nativeFormalAdjointRow_restrict (hΩ : MeasurableSet Ω)
    (h : ℝ) (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (hb : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (b j))
    (c : DerivLp n ∞ univ) (φ : NativeTest n) :
    restrictDerivLp (subset_univ Ω) (nativeFormalAdjointRow (Ω := univ) h a ha b hb c φ) =
      nativeFormalAdjointRow (Ω := Ω) h a ha b hb (restrictDerivLp (subset_univ Ω) c) φ := by
  simp only [nativeFormalAdjointRow, map_add, map_sub, map_smul, map_sum,
    restrictDerivLp_lpSMul hΩ, domainJetRow, restrictDerivLp_univ_eq]

theorem domainJetRow_coefficient_second (hΩ : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (A : List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ β, (A β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ] PDE.iteratedPartialDeriv β a)
    (φ : NativeTest n) (j i : Fin n) :
    domainJetRow Ω [j,i] (coefficientMultiplierLinear a ha φ) =
      restrictDerivLp (subset_univ Ω) (A []) • domainJetRow Ω [j,i] φ +
      restrictDerivLp (subset_univ Ω) (A [j]) • domainJetRow Ω [i] φ +
      restrictDerivLp (subset_univ Ω) (A [i]) • domainJetRow Ω [j] φ +
      restrictDerivLp (subset_univ Ω) (A [j,i]) • domainJetRow Ω [] φ := by
  have heq : nativeTestJetLinear [j,i] (coefficientMultiplierLinear a ha φ) =
      A [] • nativeTestJetLinear [j,i] φ + A [j] • nativeTestJetLinear [i] φ +
      A [i] • nativeTestJetLinear [j] φ + A [j,i] • nativeTestJetLinear [] φ := by
    rw [nativeTestJetLinear_eq]
    change testJetLp (coefficientProductTest a ha (asGlobalTest φ)) [j,i] = _
    rw [testJetLp_coefficient_product_word a ha A hA]
    simp only [derivativeSplits, List.map_cons, List.map_nil, List.map_append,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, nativeTestJetLinear_eq]
    abel
  unfold domainJetRow
  rw [heq]
  simp only [map_add, restrictDerivLp_lpSMul hΩ]

def nativeAdjointFirst (h : ℝ)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ) (j : Fin n) : DerivLp n ∞ univ :=
  h ^ 2 • (∑ i, J (.inr (.inr (i,j))) [i]) - h • J (.inr (.inl j)) []

def nativeAdjointZero (h : ℝ)
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ) : DerivLp n ∞ univ :=
  h ^ 2 • (∑ i, ∑ j, J (.inr (.inr (i,j))) [j,i]) -
    h • (∑ j, J (.inr (.inl j)) [j]) + J (.inl ()) []

end WeightedCalderon.Friedrichs
