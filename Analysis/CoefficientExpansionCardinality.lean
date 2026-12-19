module

public import CoefficientDerivativeExpansion

/-!
# Uniform size bound for the constructed mixed chain expansion

Each derivative hits the coefficient, one of l value coordinates, or
one existing derivative factor. The proved factor-count invariant
therefore gives an explicit bound uniform over derivative words.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

variable {n l : ℕ} {ι : Type*}

theorem length_flatMap_le_uniform {α β : Type*}
    (xs : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ xs, (f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    simpa only [Nat.add_comm] using
      add_le_add (hf a (List.mem_cons_self)) (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)))

theorem coefficientDerivativeExpansion_length_le
    (m Q : ℕ) (α : List (Fin n)) (t : CoefficientProductTerm n l ι)
    (hα : α.length ≤ m) (ht : t.2.length ≤ Q) :
    (coefficientDerivativeExpansion α t).length ≤ (1 + l + Q + m) ^ α.length := by
  induction α with
  | nil => simp [coefficientDerivativeExpansion]
  | cons i α ih =>
    have hαm : α.length ≤ m := by simp only [List.length_cons] at hα; omega
    have hprev := ih hαm
    have hbranch : ∀ s ∈ coefficientDerivativeExpansion α t,
        (differentiateCoefficientProduct i s).length ≤ 1 + l + Q + m := by
      intro s hs
      have hh := (coefficientDerivativeExpansion_invariants α t s hs).2.2.2.1
      rw [differentiateCoefficientProduct_length]
      omega
    change ((coefficientDerivativeExpansion α t).flatMap (differentiateCoefficientProduct i)).length ≤ _
    calc
      _ ≤ (coefficientDerivativeExpansion α t).length * (1 + l + Q + m) :=
        length_flatMap_le_uniform _ _ _ hbranch
      _ ≤ (1 + l + Q + m) ^ α.length * (1 + l + Q + m) :=
        Nat.mul_le_mul_right _ hprev
      _ = _ := by rw [List.length_cons, pow_succ]


end WeightedCalderon.Nonlinear
