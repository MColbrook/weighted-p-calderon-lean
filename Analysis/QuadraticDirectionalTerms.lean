module

public import QuadraticDirectionalFormula
public import CoefficientQuadraticSobolev

/-!
# The actual quadratic directional derivative is the constructed term sum

There are two two-factor terms and l three-factor terms for each i,j.
Every base term has zero factor-derivative order, at most one mixed
coefficient derivative and exactly one external difference component.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ}

def quadraticFirstTerm (i j : Fin l) : CoefficientProductTerm n l (Fin l) :=
  ([], [(Sum.inr i,[]),(Sum.inl j,[])])

def quadraticSecondTerm (i j : Fin l) : CoefficientProductTerm n l (Fin l) :=
  ([], [(Sum.inl i,[]),(Sum.inr j,[])])

def quadraticThirdTerm (i j a : Fin l) : CoefficientProductTerm n l (Fin l) :=
  ([Sum.inr a], [(Sum.inl i,[]),(Sum.inl j,[]),(Sum.inr a,[])])

theorem quadraticFirstTerm_properties (i j : Fin l) :
    (quadraticFirstTerm (n := n) i j).1.length ≤ 1 ∧
    2 ≤ (quadraticFirstTerm (n := n) i j).2.length ∧
    (quadraticFirstTerm (n := n) i j).2.length ≤ 3 ∧
    factorDerivativeOrder (quadraticFirstTerm (n := n) i j).2 = 0 ∧
    externalFactorLabels (quadraticFirstTerm (n := n) i j).2 = [i] :=
  by norm_num [quadraticFirstTerm, quadraticSecondTerm, quadraticThirdTerm,
    factorDerivativeOrder, externalFactorLabels] <;> rfl

theorem quadraticSecondTerm_properties (i j : Fin l) :
    (quadraticSecondTerm (n := n) i j).1.length ≤ 1 ∧
    2 ≤ (quadraticSecondTerm (n := n) i j).2.length ∧
    (quadraticSecondTerm (n := n) i j).2.length ≤ 3 ∧
    factorDerivativeOrder (quadraticSecondTerm (n := n) i j).2 = 0 ∧
    externalFactorLabels (quadraticSecondTerm (n := n) i j).2 = [j] :=
  by norm_num [quadraticFirstTerm, quadraticSecondTerm, quadraticThirdTerm,
    factorDerivativeOrder, externalFactorLabels] <;> rfl

theorem quadraticThirdTerm_properties (i j a : Fin l) :
    (quadraticThirdTerm (n := n) i j a).1.length ≤ 1 ∧
    2 ≤ (quadraticThirdTerm (n := n) i j a).2.length ∧
    (quadraticThirdTerm (n := n) i j a).2.length ≤ 3 ∧
    factorDerivativeOrder (quadraticThirdTerm (n := n) i j a).2 = 0 ∧
    externalFactorLabels (quadraticThirdTerm (n := n) i j a).2 = [a] :=
  by norm_num [quadraticFirstTerm, quadraticSecondTerm, quadraticThirdTerm,
    factorDerivativeOrder, externalFactorLabels] <;> rfl

theorem quadraticScalarDirectional_eq_terms
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (z d : ℝ^n → ℝ^l) (x : ℝ^n) :
    quadraticScalarDirectional C x (z x) (d x) =
      ∑ i : Fin l, ∑ j : Fin l,
        (coefficientProductValue (C i j) z (fun a Y => d Y a) (quadraticFirstTerm i j) x +
        coefficientProductValue (C i j) z (fun a Y => d Y a) (quadraticSecondTerm i j) x +
        ∑ a : Fin l, coefficientProductValue (C i j) z (fun b Y => d Y b)
          (quadraticThirdTerm i j a) x) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [quadraticFirstTerm, quadraticSecondTerm, quadraticThirdTerm,
    coefficientProductValue, coefficientWord, derivativeFactorProduct,
    substitutionFactorInput, PDE.iteratedPartialDeriv, mul_one]
  rw [Finset.mul_sum]
  have hs : (∑ a : Fin l,
      z x i * z x j * (coefficientPartial (Sum.inr a) (C i j) (x,z x) * d x a)) =
      ∑ a : Fin l, coefficientPartial (Sum.inr a) (C i j) (x,z x) *
        (z x i * (z x j * d x a)) := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hs]
  ring


end

end WeightedCalderon.Nonlinear
