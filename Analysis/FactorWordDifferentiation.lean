module

public import VariableCoefficientChain

/-!
# Construct the actual derivative expansion of a finite scalar product

Each factor records an input label and its actual coordinate derivative word.
Differentiation constructs one finite product for each factor hit.
The labels, number of factors, and total derivative order are proved
invariants. The analytic identity is proved from the genuine product rule.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ} {ι : Type*}

abbrev DerivativeFactor (n : ℕ) (ι : Type*) := ι × List (Fin n)

def derivativeFactorProduct (u : ι → ℝ^n → ℝ) :
    List (DerivativeFactor n ι) → ℝ^n → ℝ
  | [], _ => 1
  | (j,w) :: fs, x => PDE.iteratedPartialDeriv w (u j) x * derivativeFactorProduct u fs x

def factorDerivativeOrder (fs : List (DerivativeFactor n ι)) : ℕ :=
  (fs.map (fun f => f.2.length)).sum

def differentiateFactorLists (i : Fin n) :
    List (DerivativeFactor n ι) → List (List (DerivativeFactor n ι))
  | [] => []
  | (j,w) :: fs =>
      ((j,i :: w) :: fs) :: (differentiateFactorLists i fs).map (fun gs => (j,w) :: gs)

theorem differentiateFactorLists_length (i : Fin n) (fs : List (DerivativeFactor n ι)) :
    (differentiateFactorLists i fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    simp only [differentiateFactorLists, List.length_cons, List.length_map, ih]

theorem differentiateFactorLists_labels (i : Fin n)
    (fs gs : List (DerivativeFactor n ι)) (hgs : gs ∈ differentiateFactorLists i fs) :
    gs.map Prod.fst = fs.map Prod.fst := by
  induction fs generalizing gs with
  | nil => simp only [differentiateFactorLists, List.not_mem_nil] at hgs
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    simp only [differentiateFactorLists, List.mem_cons] at hgs
    rcases hgs with rfl | hgs
    · rfl
    · obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hgs
      simpa only [List.map_cons] using congrArg (List.cons j) (ih ys hys)

theorem differentiateFactorLists_factorCount (i : Fin n)
    (fs gs : List (DerivativeFactor n ι)) (hgs : gs ∈ differentiateFactorLists i fs) :
    gs.length = fs.length := by
  have h := congrArg List.length (differentiateFactorLists_labels i fs gs hgs)
  simpa only [List.length_map] using h

theorem differentiateFactorLists_order (i : Fin n)
    (fs gs : List (DerivativeFactor n ι)) (hgs : gs ∈ differentiateFactorLists i fs) :
    factorDerivativeOrder gs = factorDerivativeOrder fs + 1 := by
  induction fs generalizing gs with
  | nil => simp only [differentiateFactorLists, List.not_mem_nil] at hgs
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    simp only [differentiateFactorLists, List.mem_cons] at hgs
    rcases hgs with rfl | hgs
    · simp only [factorDerivativeOrder, List.map_cons, List.sum_cons, List.length_cons]
      omega
    · obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hgs
      have hh := ih ys hys
      simp only [factorDerivativeOrder, List.map_cons, List.sum_cons] at hh ⊢
      omega

theorem derivativeFactorProduct_contDiff (u : ι → ℝ^n → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (fs : List (DerivativeFactor n ι)) :
    ContDiff ℝ ∞ (derivativeFactorProduct u fs) := by
  induction fs with
  | nil => exact contDiff_const
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    exact (PDE.contDiff_top_iteratedPartialDeriv (hu j) w).mul ih

theorem sum_derivativeFactorProduct_cons (u : ι → ℝ^n → ℝ)
    (f : DerivativeFactor n ι) (terms : List (List (DerivativeFactor n ι))) (x : ℝ^n) :
    (terms.map (fun gs => derivativeFactorProduct u (f :: gs) x)).sum =
      PDE.iteratedPartialDeriv f.2 (u f.1) x *
        (terms.map (fun gs => derivativeFactorProduct u gs x)).sum := by
  rcases f with ⟨j,w⟩
  induction terms with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons gs terms ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [derivativeFactorProduct, mul_add]

set_option maxHeartbeats 600000 in
theorem partialDeriv_derivativeFactorProduct (u : ι → ℝ^n → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (i : Fin n)
    (fs : List (DerivativeFactor n ι)) :
    PDE.partialDeriv i (derivativeFactorProduct u fs) =
      fun x => ((differentiateFactorLists i fs).map
        (fun gs => derivativeFactorProduct u gs x)).sum := by
  induction fs with
  | nil =>
    funext x
    simp only [derivativeFactorProduct, differentiateFactorLists, List.map_nil, List.sum_nil]
    exact PDE.partialDeriv_const (i := i) (x := x) (1 : ℝ)
  | cons f fs ih =>
    rcases f with ⟨j,w⟩
    funext x
    change PDE.partialDeriv i
      (fun Y => PDE.iteratedPartialDeriv w (u j) Y * derivativeFactorProduct u fs Y) x = _
    rw [PDE.partialDeriv_mul
      ((PDE.contDiff_top_iteratedPartialDeriv (hu j) w).differentiable (by simp) x)
      ((derivativeFactorProduct_contDiff u hu fs).differentiable (by simp) x)]
    rw [congrFun ih x]
    simp only [differentiateFactorLists, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    change PDE.iteratedPartialDeriv (i :: w) (u j) x * derivativeFactorProduct u fs x +
      PDE.iteratedPartialDeriv w (u j) x *
        ((differentiateFactorLists i fs).map (fun gs => derivativeFactorProduct u gs x)).sum =
      derivativeFactorProduct u ((j,i :: w) :: fs) x +
        ((differentiateFactorLists i fs).map
          (fun gs => derivativeFactorProduct u ((j,w) :: gs) x)).sum
    rw [sum_derivativeFactorProduct_cons]
    rfl


end

end WeightedCalderon.Nonlinear
