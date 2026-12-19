module

public import CoefficientDerivativeExpansion

/-!
# Locate the unique genuine difference factor

The external-label invariant of the constructed chain expansion implies
that exactly one factor is a derivative of the designated difference.
All remaining factors are derivatives of components of the state.
The position may change, but uniqueness and the original label do not.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

noncomputable section

variable {n l : ℕ} {ι : Type*}

theorem externalFactorLabels_nil_factor
    (fs : List (DerivativeFactor n (Fin l ⊕ ι)))
    (hf : externalFactorLabels fs = [])
    (f : DerivativeFactor n (Fin l ⊕ ι)) (hmem : f ∈ fs) :
    ∃ j : Fin l, f.1 = Sum.inl j := by
  induction fs with
  | nil => simp at hmem
  | cons g fs ih =>
    rcases g with ⟨lab,w⟩
    cases lab with
    | inl j =>
      have htail : externalFactorLabels fs = [] := by
        simpa only [externalFactorLabels, List.map_cons, List.filterMap_cons,
          Sum.elim_inl] using hf
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨j,rfl⟩
      · exact ih htail hmem
    | inr j =>
      simp only [externalFactorLabels, List.map_cons, List.filterMap_cons,
        Sum.elim_inr, List.cons_ne_nil] at hf

theorem externalFactorLabels_singleton_position
    (fs : List (DerivativeFactor n (Fin l ⊕ ι))) (a : ι)
    (hf : externalFactorLabels fs = [a]) :
    ∃ i : Fin fs.length, (fs.get i).1 = Sum.inr a ∧
      ∀ j : Fin fs.length, j ≠ i → ∃ b : Fin l, (fs.get j).1 = Sum.inl b := by
  induction fs with
  | nil => simp [externalFactorLabels] at hf
  | cons f fs ih =>
    rcases f with ⟨lab,w⟩
    cases lab with
    | inl b =>
      have htail : externalFactorLabels fs = [a] := by
        simpa only [externalFactorLabels, List.map_cons, List.filterMap_cons,
          Sum.elim_inl] using hf
      obtain ⟨i,hi,hothers⟩ := ih htail
      refine ⟨i.succ, ?_, ?_⟩
      · change (fs.get i).1 = Sum.inr a
        exact hi
      · intro j
        refine Fin.cases ?_ (fun r => ?_) j
        · intro _
          exact ⟨b,rfl⟩
        · intro hr
          change ∃ b : Fin l, (fs.get r).1 = Sum.inl b
          exact hothers r (fun heq => hr (congrArg Fin.succ heq))
    | inr b =>
      have hcons : b :: externalFactorLabels fs = [a] := by
        simpa only [externalFactorLabels, List.map_cons, List.filterMap_cons,
          Sum.elim_inr] using hf
      obtain ⟨rfl,htail⟩ := List.cons.inj hcons
      refine ⟨0,rfl,?_⟩
      intro j
      refine Fin.cases ?_ (fun r => ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        change ∃ b : Fin l, (fs.get r).1 = Sum.inl b
        exact externalFactorLabels_nil_factor fs htail (fs.get r) (List.get_mem fs r)

theorem coefficientDerivativeExpansion_unique_difference
    (α : List (Fin n)) (t s : CoefficientProductTerm n l ι)
    (a : ι) (ht : externalFactorLabels t.2 = [a])
    (hs : s ∈ coefficientDerivativeExpansion α t) :
    ∃ i : Fin s.2.length, (s.2.get i).1 = Sum.inr a ∧
      ∀ j : Fin s.2.length, j ≠ i → ∃ b : Fin l, (s.2.get j).1 = Sum.inl b := by
  have he := (coefficientDerivativeExpansion_invariants α t s hs).2.2.2.2
  exact externalFactorLabels_singleton_position s.2 a (he.trans ht)


end

end WeightedCalderon.Nonlinear
