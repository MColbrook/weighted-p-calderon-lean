module

public import QuadraticPerturbationBound
public import ModelConjugation

/-!
# Literal smooth second-order perturbations of the product model

The coefficient record contains actual globally smooth real functions.
The bounds record lists the seven actual pointwise coefficient bounds.
Neither record assumes an operator estimate, PDE solution, or inverse.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

structure SmoothTestCoefficients (n : ℕ) where
  zeroth : Space n → ℝ
  first : Fin n → Space n → ℝ
  second : Fin n → Fin n → Space n → ℝ
  zeroth_smooth : ContDiff ℝ ∞ zeroth
  first_smooth : ∀ i, ContDiff ℝ ∞ (first i)
  second_smooth : ∀ i j, ContDiff ℝ ∞ (second i j)

structure TestCoefficientBounds (Ω : TopologicalSpace.Opens (Space n))
    (h C : ℝ) (q : SmoothTestCoefficients n) : Prop where
  zeroth : ∀ x ∈ Ω, |q.zeroth x| ≤ C
  first : ∀ i x, x ∈ Ω → |q.first i x| ≤ C
  first_derivative : ∀ i x, x ∈ Ω → |scaledCoefficientDerivative h i (q.first i) x| ≤ C
  second : ∀ i j x, x ∈ Ω → |q.second i j x| ≤ C
  second_derivative_left :
    ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h i (q.second i j) x| ≤ C
  second_derivative_right :
    ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h j (q.second i j) x| ≤ C
  second_derivative_twice : ∀ i j x, x ∈ Ω →
    |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (q.second i j)) x| ≤ C

def SmoothTestCoefficients.operator (q : SmoothTestCoefficients n) (h : ℝ) :
    Module.End ℝ (SmoothTest Ω) :=
  scaledSecondOrderTestOperator h q.zeroth q.zeroth_smooth q.first q.first_smooth
    q.second q.second_smooth

def SmoothTestCoefficients.formalAdjoint (q : SmoothTestCoefficients n) (h : ℝ) :
    Module.End ℝ (SmoothTest Ω) :=
  scaledSecondOrderTestFormalAdjoint h q.zeroth q.zeroth_smooth q.first q.first_smooth
    q.second q.second_smooth

theorem SmoothTestCoefficients.pairing_adjoint (q : SmoothTestCoefficients n)
    (h : ℝ) (φ ψ : SmoothTest Ω) :
    pairing (q.operator h φ) ψ = pairing φ (q.formalAdjoint h ψ) :=
  scaledSecondOrderTest_formalAdjoint h q.zeroth q.zeroth_smooth q.first q.first_smooth
    q.second q.second_smooth φ ψ

def perturbedProductModel (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    Module.End ℝ (SmoothTest Ω) :=
  productModelForward p h a b k hk + q.operator h

def perturbedProductModelFormalAdjoint (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    Module.End ℝ (SmoothTest Ω) :=
  productModelFormalAdjoint p h a b k hk + q.formalAdjoint h

theorem perturbedProductModel_pairing_adjoint (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n)
    (φ ψ : SmoothTest Ω) :
    pairing (perturbedProductModel p h a b k hk q φ) ψ =
      pairing φ (perturbedProductModelFormalAdjoint p h a b k hk q ψ) := by
  simp only [perturbedProductModel, perturbedProductModelFormalAdjoint,
    LinearMap.add_apply, pairing_add_left, pairing_add_right,
    productModel_formalAdjoint, SmoothTestCoefficients.pairing_adjoint]

def conjugatedPerturbedProductModel (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    Module.End ℝ (SmoothTest Ω) :=
  exponentialConjugation (-quadraticPhase K a) (quadraticPhase_contDiff K a).neg
    (perturbedProductModel p h a b k hk q)

def conjugatedPerturbedProductModelAdjoint (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    Module.End ℝ (SmoothTest Ω) :=
  exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
    (perturbedProductModelFormalAdjoint p h a b k hk q)

theorem conjugatedPerturbedProductModelAdjoint_apply (p h K : ℝ)
    (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (q : SmoothTestCoefficients n) (φ : SmoothTest Ω) :
    conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ =
      modelSymmetric p h K a b k hk φ + axialSkew p h K a φ +
        exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
          (q.formalAdjoint h) φ := by
  simp only [conjugatedPerturbedProductModelAdjoint,
    perturbedProductModelFormalAdjoint, map_add,
    quadraticConjugation_productModelAdjoint p h K a b hab k hk, LinearMap.add_apply]

theorem conjugatedPerturbedProductModel_pairing_adjoint (p h K : ℝ)
    (a b : Fin n) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (q : SmoothTestCoefficients n) (φ ψ : SmoothTest Ω) :
    pairing (conjugatedPerturbedProductModel p h K a b k hk q φ) ψ =
      pairing φ (conjugatedPerturbedProductModelAdjoint p h K a b k hk q ψ) := by
  have hp := pairing_exponentialConjugation_adjoint
    (-quadraticPhase K a) (quadraticPhase_contDiff K a).neg
    (perturbedProductModel p h a b k hk q)
    (perturbedProductModelFormalAdjoint p h a b k hk q)
    (perturbedProductModel_pairing_adjoint p h a b k hk q) φ ψ
  simpa only [neg_neg, conjugatedPerturbedProductModel,
    conjugatedPerturbedProductModelAdjoint] using! hp

theorem conjugatedPerturbation_bound (h K L C : ℝ)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hsmall : h * K ≤ 1)
    (hL : 0 ≤ L) (a : Fin n) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (q : SmoothTestCoefficients n) (hC : 0 ≤ C) (hq : TestCoefficientBounds Ω h C q)
    (φ : SmoothTest Ω) :
    ‖toL2 (exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (q.formalAdjoint h) φ)‖ ≤ h * quadraticPerturbationConstant n C L * testH2Norm h φ :=
  quadraticConjugatedPerturbation_norm_bound h K L hh hh1 hK hsmall hL a hslab
    q.zeroth q.zeroth_smooth q.first q.first_smooth q.second q.second_smooth C hC
    hq.zeroth hq.first hq.first_derivative hq.second hq.second_derivative_left
    hq.second_derivative_right hq.second_derivative_twice φ


end

end WeightedCalderon.CompactTest
