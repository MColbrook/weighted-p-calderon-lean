module

public import VariableCoefficientChain
public import ParameterDivergenceDerivative

/-!
# Mixed coefficient words agree with the source's spatial/value order

Schwarz symmetry and the project's existing proved constant-evaluation
derivative identity give actual mixed-partial commutation. The permutation
induction follows PDEAtlas Team's WeakDerivatives/Definitions.lean at
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Spatial/value normal forms are actual finite words, with exact total order.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Set SobolevSpace
open WeightedCalderon.Profile
open scoped Sobolev ContDiff

noncomputable section

variable {n l : ℕ}

theorem coefficientPartial_commute
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C)
    (i j : Fin n ⊕ Fin l) :
    coefficientPartial i (coefficientPartial j C) =
      coefficientPartial j (coefficientPartial i C) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ C) x :=
    (hC.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
  change fderiv ℝ (fun y => fderiv ℝ C y (productCoordinateDirection j)) x
      (productCoordinateDirection i) =
    fderiv ℝ (fun y => fderiv ℝ C y (productCoordinateDirection i)) x
      (productCoordinateDirection j)
  rw [fderiv_fderiv_const_eval C x _ _ hd, fderiv_fderiv_const_eval C x _ _ hd]
  exact hC.contDiffAt.isSymmSndFDerivAt (by simp)
    (productCoordinateDirection i) (productCoordinateDirection j)

theorem coefficientWord_congr_perm
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C)
    {α β : List (Fin n ⊕ Fin l)} (hperm : α.Perm β) :
    coefficientWord α C = coefficientWord β C := by
  induction hperm generalizing C with
  | nil => rfl
  | cons a _ ih =>
    simp only [coefficientWord, ih hC]
  | swap a b w =>
    simpa only [coefficientWord] using
      (coefficientPartial_commute (coefficientWord_contDiff hC w) a b).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hC).trans (ih₂ hC)

def spatialCoefficientIndices : List (Fin n ⊕ Fin l) → List (Fin n)
  | [] => []
  | Sum.inl i :: w => i :: spatialCoefficientIndices w
  | Sum.inr _ :: w => spatialCoefficientIndices w

def valueCoefficientIndices : List (Fin n ⊕ Fin l) → List (Fin l)
  | [] => []
  | Sum.inl _ :: w => valueCoefficientIndices w
  | Sum.inr i :: w => i :: valueCoefficientIndices w

theorem perm_cons_through_prefix {ι : Type*} (a : ι) (u v : List ι) :
    (a :: (u ++ v)).Perm (u ++ a :: v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    exact (List.Perm.swap b a (u ++ v)).trans (List.Perm.cons b ih)

theorem coefficientWord_normal_perm (w : List (Fin n ⊕ Fin l)) :
    w.Perm ((spatialCoefficientIndices w).map Sum.inl ++
      (valueCoefficientIndices w).map Sum.inr) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl i =>
      simpa only [spatialCoefficientIndices, valueCoefficientIndices,
        List.map_cons, List.cons_append] using List.Perm.cons (Sum.inl i) ih
    | inr i =>
      simpa only [spatialCoefficientIndices, valueCoefficientIndices, List.map_cons] using
        (List.Perm.cons (Sum.inr i) ih).trans
          (perm_cons_through_prefix (Sum.inr i)
            ((spatialCoefficientIndices w).map Sum.inl)
            ((valueCoefficientIndices w).map Sum.inr))

theorem coefficientWord_normal_order (w : List (Fin n ⊕ Fin l)) :
    (spatialCoefficientIndices w).length + (valueCoefficientIndices w).length = w.length := by
  simpa only [List.length_append, List.length_map] using
    (coefficientWord_normal_perm w).length_eq.symm

theorem coefficientWord_bound_of_spatial_value_bounds
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C)
    (S : Set ((ℝ^n) × (ℝ^l))) (N : ℕ) (A : ℝ)
    (hbound : ∀ α : List (Fin n), ∀ β : List (Fin l),
      α.length + β.length ≤ N → ∀ p ∈ S,
        |coefficientWord (α.map Sum.inl ++ β.map Sum.inr) C p| ≤ A) :
    ∀ w : List (Fin n ⊕ Fin l), w.length ≤ N → ∀ p ∈ S,
      |coefficientWord w C p| ≤ A := by
  intro w hw p hp
  rw [coefficientWord_congr_perm hC (coefficientWord_normal_perm w)]
  exact hbound _ _ (by rwa [coefficientWord_normal_order]) p hp


end

end WeightedCalderon.Nonlinear
