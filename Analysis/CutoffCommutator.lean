module

public import NativeFullLinearOperator
public import NativeSobolevOperator

/-!
# The literal cutoff commutator is h times an actual first-order operator

The four finite-index families retain each product-rule term separately.
No symmetry of the principal matrix is required. The identity first holds
on genuine compact smooth tests; Sobolev extension is proved separately.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev Distributions

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

abbrev CutoffCommutatorIndex (n : ℕ) :=
  (Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n))

def cutoffCommutatorWord : CutoffCommutatorIndex n → List (Fin n)
  | .inl _ => []
  | .inr (.inl (_,j)) => [j]
  | .inr (.inr (.inl (i,_))) => [i]
  | .inr (.inr (.inr _)) => []

def cutoffCommutatorCoefficient (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ) (ψ : Space n → ℝ) :
    CutoffCommutatorIndex n → Space n → ℝ
  | .inl (i,j) => fun x => h * F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] ψ x
  | .inr (.inl (i,j)) => fun x => F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i] ψ x
  | .inr (.inr (.inl (i,j))) => fun x => F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [j] ψ x
  | .inr (.inr (.inr j)) => fun x => F (.inr (.inl j)) x * PDE.iteratedPartialDeriv [j] ψ x

theorem cutoffCommutatorWord_length (t : CutoffCommutatorIndex n) :
    (cutoffCommutatorWord t).length ≤ 1 := by
  rcases t with ij | (ij | (ij | j)) <;> simp [cutoffCommutatorWord]

theorem cutoffCommutatorCoefficient_contDiff (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (t : CutoffCommutatorIndex n) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffCommutatorCoefficient h F ψ t) := by
  rcases t with ij | (ij | (ij | j))
  · exact (contDiff_const.mul (hF _)).mul (PDE.contDiff_top_iteratedPartialDeriv hψ _)
  · exact (hF _).mul (PDE.contDiff_top_iteratedPartialDeriv hψ _)
  · exact (hF _).mul (PDE.contDiff_top_iteratedPartialDeriv hψ _)
  · exact (hF _).mul (PDE.contDiff_top_iteratedPartialDeriv hψ _)

theorem nativeFullWordOperator_apply (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t)) (φ : NativeTest n) (x : Space n) :
    nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ x =
      F (.inl ()) x * φ.toFun x +
      (∑ j : Fin n, h * F (.inr (.inl j)) x * PDE.iteratedPartialDeriv [j] φ.toFun x) +
      ∑ i : Fin n, ∑ j : Fin n,
        h ^ 2 * F (.inr (.inr (i,j))) x * PDE.iteratedPartialDeriv [i,j] φ.toFun x := by
  rw [nativeWordOperatorLinear_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    fullLinearDerivativeWord, List.length_nil, List.length_cons, Nat.zero_add,
    Nat.reduceAdd, pow_zero, pow_one, one_mul, PDE.iteratedPartialDeriv]
  simp only [add_assoc]

set_option maxHeartbeats 1500000 in
theorem nativeFull_cutoff_commutator (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (φ : NativeTest n) :
    nativeWordOperatorLinear h F hF fullLinearDerivativeWord
        (coefficientMultiplierLinear ψ hψ φ) -
      coefficientMultiplierLinear ψ hψ (nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ) =
      h • nativeWordOperatorLinear h (cutoffCommutatorCoefficient h F ψ)
        (cutoffCommutatorCoefficient_contDiff h F hF ψ hψ) cutoffCommutatorWord φ := by
  ext x
  have hm1 (j : Fin n) : PDE.iteratedPartialDeriv [j] (fun y => ψ y * φ.toFun y) x =
      ψ x * PDE.iteratedPartialDeriv [j] φ.toFun x + PDE.iteratedPartialDeriv [j] ψ x * φ.toFun x := by
    simpa only [derivativeSplits, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      PDE.iteratedPartialDeriv, zero_add, add_zero] using
      (SobolevSpace.iteratedPartialDeriv_mul_eq_sum_split [j] ψ φ.toFun hψ φ.contDiff) x
  have hm2 (i j : Fin n) : PDE.iteratedPartialDeriv [i,j] (fun y => ψ y * φ.toFun y) x =
      ψ x * PDE.iteratedPartialDeriv [i,j] φ.toFun x +
      PDE.iteratedPartialDeriv [j] ψ x * PDE.iteratedPartialDeriv [i] φ.toFun x +
      PDE.iteratedPartialDeriv [i] ψ x * PDE.iteratedPartialDeriv [j] φ.toFun x +
      PDE.iteratedPartialDeriv [i,j] ψ x * φ.toFun x := by
    simpa only [derivativeSplits, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, PDE.iteratedPartialDeriv,
      zero_add, add_zero, add_assoc] using
      (SobolevSpace.iteratedPartialDeriv_mul_eq_sum_split [i,j] ψ φ.toFun hψ φ.contDiff) x
  change nativeWordOperatorLinear h F hF fullLinearDerivativeWord (coefficientMultiplierLinear ψ hψ φ) x -
      ψ x * nativeWordOperatorLinear h F hF fullLinearDerivativeWord φ x =
    h * nativeWordOperatorLinear h (cutoffCommutatorCoefficient h F ψ)
      (cutoffCommutatorCoefficient_contDiff h F hF ψ hψ) cutoffCommutatorWord φ x
  rw [nativeFullWordOperator_apply, nativeFullWordOperator_apply, nativeWordOperatorLinear_apply]
  have hc : (coefficientMultiplierLinear ψ hψ φ).toFun = fun y => ψ y * φ.toFun y := rfl
  rw [hc]
  simp only [hm1, hm2]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, cutoffCommutatorWord,
    cutoffCommutatorCoefficient, List.length_nil, List.length_cons,
    Nat.zero_add, pow_zero, pow_one, one_mul, PDE.iteratedPartialDeriv,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  have hfirst (j : Fin n) : h * PDE.partialDeriv j ψ x * F (.inr (.inl j)) x * φ.toFun x =
      h * φ.toFun x * F (.inr (.inl j)) x * PDE.partialDeriv j ψ x := by ring
  have hleft (i j : Fin n) :
      h ^ 2 * PDE.partialDeriv i φ.toFun x * F (.inr (.inr (i,j))) x * PDE.partialDeriv j ψ x =
        h ^ 2 * F (.inr (.inr (i,j))) x * PDE.partialDeriv j ψ x * PDE.partialDeriv i φ.toFun x := by ring
  have hright (i j : Fin n) :
      h ^ 2 * PDE.partialDeriv i ψ x * F (.inr (.inr (i,j))) x * PDE.partialDeriv j φ.toFun x =
        h ^ 2 * F (.inr (.inr (i,j))) x * PDE.partialDeriv i ψ x * PDE.partialDeriv j φ.toFun x := by ring
  simp only [hfirst, hleft, hright]
  ring


end WeightedCalderon.Friedrichs
