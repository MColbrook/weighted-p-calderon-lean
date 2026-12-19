module

public import QuadraticPhase
public import ModelOperators

/-!
# The exact conjugated source model

All equalities below are equalities of the actual differential operators on
smooth compactly supported tests. In particular the model estimate applies
to the formal adjoint of the literal exponentially conjugated P0,h.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem productModelFormalAdjoint_square (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    productModelFormalAdjoint (Ω := Ω) p h a b k hk =
      (scaledAxialDerivative h a - constantOperator (p / 2)) ^ 2 +
        transverseDiffusion k hk h a b - constantOperator ((p - 2) ^ 2 / 4) := by
  apply LinearMap.ext
  intro φ
  simp only [productModelFormalAdjoint_apply, pow_two, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, constantOperator_apply,
    scaledAxialDerivative, LinearMap.smul_apply, map_sub, map_smul, smul_sub,
    smul_smul]
  module

theorem modelSum_square (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    (scaledAxialDerivative (Ω := Ω) h a + axialMultiplier p h K a) ^ 2 +
        transverseDiffusion k hk h a b - constantOperator ((p - 2) ^ 2 / 4) =
      modelSymmetric p h K a b k hk + axialSkew p h K a := by
  rw [pow_two, add_mul, mul_add, mul_add, scaledAxial_product_relation,
    modelSymmetric_ring, axialSkew_ring]
  noncomm_ring

theorem quadraticConjugation_transverse (h K : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    exponentialConjugation (Ω := Ω) (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (transverseDiffusion k hk h a b) = transverseDiffusion k hk h a b := by
  have hb := quadraticConjugation_other_coordinate (Ω := Ω) K a b hab.symm
  have hj (j : Fin n) (hja : j ≠ a) :
      exponentialConjugation (Ω := Ω) (quadraticPhase K a) (quadraticPhase_contDiff K a)
        (weightedSecond k hk h b j) = weightedSecond k hk h b j := by
    simp only [weightedSecond, fastMultiplier, exponentialConjugation_comp,
      exponentialConjugation_multiplier,
      quadraticConjugation_other_coordinate K a j hja]
  simp only [transverseDiffusion, map_add, map_smul, exponentialConjugation_comp,
    hb, map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j hjmem
  apply hj
  have hja : j ∈ Finset.univ.erase a :=
    (Finset.mem_erase.mp hjmem).2
  exact (Finset.mem_erase.mp hja).1

theorem quadraticConjugation_productModelAdjoint (p h K : ℝ)
    (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    exponentialConjugation (Ω := Ω) (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (productModelFormalAdjoint p h a b k hk) =
        modelSymmetric p h K a b k hk + axialSkew p h K a := by
  rw [productModelFormalAdjoint_square, map_sub, map_add, map_pow,
    quadraticConjugation_shifted_axial, quadraticConjugation_transverse h K a b hab,
    exponentialConjugation_constant, modelSum_square]

/-- The literal e^ψ P0,h e^(-ψ), where ψ=−K x_a²/2. -/
def conjugatedProductModel (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : Module.End ℝ (SmoothTest Ω) :=
  exponentialConjugation (-quadraticPhase K a) (quadraticPhase_contDiff K a).neg
    (productModelForward p h a b k hk)

theorem conjugatedProductModel_formalAdjoint (p h K : ℝ)
    (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (φ ψ : SmoothTest Ω) :
    pairing (conjugatedProductModel p h K a b k hk φ) ψ =
      pairing φ (modelSymmetric p h K a b k hk ψ + axialSkew p h K a ψ) := by
  have hadjpair := pairing_exponentialConjugation_adjoint
    (-quadraticPhase K a) (quadraticPhase_contDiff K a).neg
    (productModelForward p h a b k hk) (productModelFormalAdjoint p h a b k hk)
    (productModel_formalAdjoint p h a b k hk) φ ψ
  simp only [neg_neg] at hadjpair
  rw [quadraticConjugation_productModelAdjoint p h K a b hab k hk] at hadjpair
  exact hadjpair


end

end WeightedCalderon.CompactTest
