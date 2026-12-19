module

public import FactorWordDifferentiation
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.List.OfFn

/-!
# Actual differentiation of a coefficient times a derivative product

The coefficient has separate spatial and value variables. The finite
expansion is constructed from its genuine mixed derivatives, the actual
derivatives of the substituted vector, and the actual product rule.
No formal chain-rule oracle or assumed derivative identity is used.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} {ι : Type*}

abbrev CoefficientProductTerm (n l : ℕ) (ι : Type*) :=
  List (Fin n ⊕ Fin l) × List (DerivativeFactor n (Fin l ⊕ ι))

def substitutionFactorInput (z : ℝ^n → ℝ^l) (v : ι → ℝ^n → ℝ) :
    (Fin l ⊕ ι) → ℝ^n → ℝ
  | Sum.inl j, x => z x j
  | Sum.inr j, x => v j x

theorem substitutionFactorInput_contDiff
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (j : Fin l ⊕ ι) : ContDiff ℝ ∞ (substitutionFactorInput z v j) := by
  cases j with
  | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hz
  | inr j => exact hv j

def coefficientProductValue (C : (ℝ^n) × (ℝ^l) → ℝ)
    (z : ℝ^n → ℝ^l) (v : ι → ℝ^n → ℝ)
    (t : CoefficientProductTerm n l ι) (x : ℝ^n) : ℝ :=
  coefficientWord t.1 C (x,z x) *
    derivativeFactorProduct (substitutionFactorInput z v) t.2 x

theorem coefficientProductValue_contDiff
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (t : CoefficientProductTerm n l ι) :
    ContDiff ℝ ∞ (coefficientProductValue C z v t) :=
  (coefficientWord_substitution_contDiff hC hz t.1).mul
    (derivativeFactorProduct_contDiff _
      (substitutionFactorInput_contDiff z hz v hv) t.2)

def differentiateCoefficientProduct (i : Fin n) (t : CoefficientProductTerm n l ι) :
    List (CoefficientProductTerm n l ι) :=
  ((Sum.inl i :: t.1, t.2) ::
    List.ofFn (fun j : Fin l =>
      (Sum.inr j :: t.1, (Sum.inl j, [i]) :: t.2))) ++
    (differentiateFactorLists i t.2).map (fun fs => (t.1,fs))

theorem differentiateCoefficientProduct_length (i : Fin n)
    (t : CoefficientProductTerm n l ι) :
    (differentiateCoefficientProduct i t).length = 1 + l + t.2.length := by
  simp only [differentiateCoefficientProduct, List.length_append, List.length_cons,
    List.length_ofFn, List.length_map, differentiateFactorLists_length]
  omega

theorem partialDeriv_coefficientProductValue
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
    (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
    (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (i : Fin n) (t : CoefficientProductTerm n l ι) :
    PDE.partialDeriv i (coefficientProductValue C z v t) =
      fun x => ((differentiateCoefficientProduct i t).map
        (fun s => coefficientProductValue C z v s x)).sum := by
  funext x
  change PDE.partialDeriv i
    (fun Y => coefficientWord t.1 C (Y,z Y) *
      derivativeFactorProduct (substitutionFactorInput z v) t.2 Y) x = _
  rw [PDE.partialDeriv_mul
    ((coefficientWord_substitution_contDiff hC hz t.1).differentiable (by simp) x)
    ((derivativeFactorProduct_contDiff _
      (substitutionFactorInput_contDiff z hz v hv) t.2).differentiable (by simp) x)]
  rw [partialDeriv_coefficient_substitution _
    ((coefficientWord_contDiff hC t.1).differentiable (by simp))
    z (hz.differentiable (by simp))]
  rw [congrFun (partialDeriv_derivativeFactorProduct _
    (substitutionFactorInput_contDiff z hz v hv) i t.2) x]
  simp only [differentiateCoefficientProduct, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, List.map_map,
    Function.comp_def, coefficientProductValue, coefficientWord,
    derivativeFactorProduct, substitutionFactorInput, PDE.iteratedPartialDeriv]
  rw [List.sum_map_mul_left, add_mul, Finset.sum_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

def externalFactorLabels (fs : List (DerivativeFactor n (Fin l ⊕ ι))) : List ι :=
  (fs.map Prod.fst).filterMap (fun j => j.elim (fun _ => none) some)

theorem differentiateCoefficientProduct_invariants
    (i : Fin n) (t s : CoefficientProductTerm n l ι)
    (hs : s ∈ differentiateCoefficientProduct i t) :
    s.1.length ≤ t.1.length + 1 ∧
    factorDerivativeOrder s.2 ≤ factorDerivativeOrder t.2 + 1 ∧
    t.2.length ≤ s.2.length ∧ s.2.length ≤ t.2.length + 1 ∧
    externalFactorLabels s.2 = externalFactorLabels t.2 := by
  simp only [differentiateCoefficientProduct, List.mem_append, List.mem_cons] at hs
  rcases hs with ((rfl | hs) | hs)
  · simp only [List.length_cons, le_refl, Nat.le_add_right,
      externalFactorLabels, and_self]
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨by simp, ?_, by simp, by simp, rfl⟩
    change 1 + factorDerivativeOrder t.2 ≤ factorDerivativeOrder t.2 + 1
    omega
  · obtain ⟨fs,hfs,rfl⟩ := List.mem_map.mp hs
    have hc := differentiateFactorLists_factorCount i t.2 fs hfs
    have ho := differentiateFactorLists_order i t.2 fs hfs
    have hl := differentiateFactorLists_labels i t.2 fs hfs
    simp only [Prod.fst, Prod.snd]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact congrArg (List.filterMap (fun j => j.elim (fun _ => none) some)) hl


end

end WeightedCalderon.Nonlinear
