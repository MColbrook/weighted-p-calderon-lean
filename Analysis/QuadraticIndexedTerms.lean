module

public import QuadraticDirectionalTerms

/-! # A single finite index for the full quadratic directional term family -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open SobolevSpace
open scoped Sobolev

variable {n l : ℕ}

abbrev QuadraticTermIndex (l : ℕ) := Fin l × Fin l × (Unit ⊕ (Unit ⊕ Fin l))

def quadraticIndexedTerm (r : QuadraticTermIndex l) : CoefficientProductTerm n l (Fin l) :=
  match r.2.2 with
  | Sum.inl _ => quadraticFirstTerm r.1 r.2.1
  | Sum.inr (Sum.inl _) => quadraticSecondTerm r.1 r.2.1
  | Sum.inr (Sum.inr a) => quadraticThirdTerm r.1 r.2.1 a

def quadraticIndexedDifference (r : QuadraticTermIndex l) : Fin l :=
  match r.2.2 with
  | Sum.inl _ => r.1
  | Sum.inr (Sum.inl _) => r.2.1
  | Sum.inr (Sum.inr a) => a

theorem quadraticIndexedTerm_properties (r : QuadraticTermIndex l) :
    (quadraticIndexedTerm (n := n) r).1.length ≤ 1 ∧
    2 ≤ (quadraticIndexedTerm (n := n) r).2.length ∧
    (quadraticIndexedTerm (n := n) r).2.length ≤ 3 ∧
    factorDerivativeOrder (quadraticIndexedTerm (n := n) r).2 = 0 ∧
    externalFactorLabels (quadraticIndexedTerm (n := n) r).2 = [quadraticIndexedDifference r] := by
  rcases r with ⟨i,j,r⟩
  rcases r with u | (u | a)
  · exact quadraticFirstTerm_properties i j
  · exact quadraticSecondTerm_properties i j
  · exact quadraticThirdTerm_properties i j a

theorem quadraticTermIndex_card :
    Fintype.card (QuadraticTermIndex l) = l * l * (l + 2) := by
  simp only [QuadraticTermIndex, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]
  ring

theorem quadraticScalarDirectional_eq_indexed_terms
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (z d : ℝ^n → ℝ^l) (x : ℝ^n) :
    quadraticScalarDirectional C x (z x) (d x) =
      ∑ r : QuadraticTermIndex l, coefficientProductValue (C r.1 r.2.1) z
        (fun a Y => d Y a) (quadraticIndexedTerm r) x := by
  rw [quadraticScalarDirectional_eq_terms]
  simp only [QuadraticTermIndex, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_unique, quadraticIndexedTerm, add_assoc]


end WeightedCalderon.Nonlinear
