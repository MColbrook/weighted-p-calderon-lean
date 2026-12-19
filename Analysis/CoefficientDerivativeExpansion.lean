module

public import CoefficientProductDifferentiation

/-!
# Finite mixed chain expansion at every spatial derivative word

This constructs the full list of actual chain and product terms.
Each term retains every external factor label, has at most one new
value factor per derivative, and uses only the proved mixed
coefficient derivatives. The exact analytic identity is kernel checked.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} {ι : Type*}

def coefficientProductSum (C : (ℝ^n) × (ℝ^l) → ℝ)
    (z : ℝ^n → ℝ^l) (v : ι → ℝ^n → ℝ)
    (ts : List (CoefficientProductTerm n l ι)) (x : ℝ^n) : ℝ :=
  (ts.map (fun t => coefficientProductValue C z v t x)).sum

theorem coefficientProductSum_contDiff
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (ts : List (CoefficientProductTerm n l ι)) :
    ContDiff ℝ ∞ (coefficientProductSum C z v ts) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih =>
    exact (coefficientProductValue_contDiff C hC z hz v hv t).add ih

theorem coefficientProductSum_append
    (C : (ℝ^n) × (ℝ^l) → ℝ)
    (z : ℝ^n → ℝ^l) (v : ι → ℝ^n → ℝ)
    (ts ss : List (CoefficientProductTerm n l ι)) (x : ℝ^n) :
    coefficientProductSum C z v (ts ++ ss) x =
      coefficientProductSum C z v ts x + coefficientProductSum C z v ss x := by
  simp only [coefficientProductSum, List.map_append, List.sum_append]

theorem partialDeriv_coefficientProductSum
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (i : Fin n) (ts : List (CoefficientProductTerm n l ι)) :
    PDE.partialDeriv i (coefficientProductSum C z v ts) =
      coefficientProductSum C z v (ts.flatMap (differentiateCoefficientProduct i)) := by
  induction ts with
  | nil =>
    funext x
    exact PDE.partialDeriv_const (i := i) (x := x) (0 : ℝ)
  | cons t ts ih =>
    funext x
    change PDE.partialDeriv i
      (fun Y => coefficientProductValue C z v t Y + coefficientProductSum C z v ts Y) x = _
    rw [PDE.partialDeriv_add
      ((coefficientProductValue_contDiff C hC z hz v hv t).differentiable (by simp) x)
      ((coefficientProductSum_contDiff C hC z hz v hv ts).differentiable (by simp) x)]
    rw [congrFun (partialDeriv_coefficientProductValue C hC z hz v hv i t) x,
      congrFun ih x]
    change coefficientProductSum C z v (differentiateCoefficientProduct i t) x +
      coefficientProductSum C z v (ts.flatMap (differentiateCoefficientProduct i)) x = _
    rw [List.flatMap_cons, coefficientProductSum_append]

def coefficientDerivativeExpansion :
    List (Fin n) → CoefficientProductTerm n l ι → List (CoefficientProductTerm n l ι)
  | [], t => [t]
  | i :: α, t => (coefficientDerivativeExpansion α t).flatMap (differentiateCoefficientProduct i)

theorem iteratedPartialDeriv_coefficientProductValue
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (α : List (Fin n)) (t : CoefficientProductTerm n l ι) :
    PDE.iteratedPartialDeriv α (coefficientProductValue C z v t) =
      coefficientProductSum C z v (coefficientDerivativeExpansion α t) := by
  induction α with
  | nil =>
    funext x
    simp only [PDE.iteratedPartialDeriv, coefficientDerivativeExpansion,
      coefficientProductSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  | cons i α ih =>
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv α (coefficientProductValue C z v t)) = _
    rw [ih, partialDeriv_coefficientProductSum C hC z hz v hv]
    rfl

theorem coefficientDerivativeExpansion_invariants
    (α : List (Fin n)) (t s : CoefficientProductTerm n l ι)
    (hs : s ∈ coefficientDerivativeExpansion α t) :
    s.1.length ≤ t.1.length + α.length ∧
    factorDerivativeOrder s.2 ≤ factorDerivativeOrder t.2 + α.length ∧
    t.2.length ≤ s.2.length ∧ s.2.length ≤ t.2.length + α.length ∧
    externalFactorLabels s.2 = externalFactorLabels t.2 := by
  induction α generalizing s with
  | nil =>
    simp only [coefficientDerivativeExpansion, List.mem_singleton] at hs
    subst s
    exact ⟨by simp, by simp, le_rfl, by simp, rfl⟩
  | cons i α ih =>
    obtain ⟨r, hr, hsr⟩ := List.mem_flatMap.mp hs
    obtain ⟨hw,ho,hlo,hhi,he⟩ := ih r hr
    obtain ⟨hws,hos,hlos,hhis,hes⟩ :=
      differentiateCoefficientProduct_invariants i r s hsr
    refine ⟨by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,
      by omega, by simp only [List.length_cons]; omega, hes.trans he⟩


end

end WeightedCalderon.Nonlinear
