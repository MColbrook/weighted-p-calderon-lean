module

public import ConjugatedTestOperator
public import QuadraticPhaseBounds

/-!
# K-independent smallness after the actual quadratic conjugation

The constant depends on the slab size and coefficient bounds, and does not
depend on h or K. The explicit restrictions h≤1 and hK≤1 discharge every
bound on the actual quadratic phase derivatives.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def quadraticPerturbationConstant (n : ℕ) (C L : ℝ) : ℝ :=
  conjugatedAdjointConstant n C L 1

theorem quadraticPerturbationConstant_nonneg (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ quadraticPerturbationConstant n C L :=
  conjugatedAdjointConstant_nonneg C L 1 hC hL zero_le_one

theorem quadraticConjugatedPerturbation_norm_bound
    (h K L : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hsmall : h * K ≤ 1)
    (hL : 0 ≤ L) (a : Fin n) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (b0 : Space n → ℝ) (hb0 : ContDiff ℝ ∞ b0)
    (b1 : Fin n → Space n → ℝ) (hb1 : ∀ i, ContDiff ℝ ∞ (b1 i))
    (b2 : Fin n → Fin n → Space n → ℝ) (hb2 : ∀ i j, ContDiff ℝ ∞ (b2 i j))
    (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ x ∈ Ω, |b0 x| ≤ C)
    (h1 : ∀ i x, x ∈ Ω → |b1 i x| ≤ C)
    (h1D : ∀ i x, x ∈ Ω → |scaledCoefficientDerivative h i (b1 i) x| ≤ C)
    (h2 : ∀ i j x, x ∈ Ω → |b2 i j x| ≤ C)
    (h2Di : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h i (b2 i j) x| ≤ C)
    (h2Dj : ∀ i j x, x ∈ Ω → |scaledCoefficientDerivative h j (b2 i j) x| ≤ C)
    (h2Dji : ∀ i j x, x ∈ Ω →
      |scaledCoefficientDerivative h j (scaledCoefficientDerivative h i (b2 i j)) x| ≤ C)
    (φ : SmoothTest Ω) :
    ‖toL2 (exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
      (scaledSecondOrderTestFormalAdjoint h b0 hb0 b1 hb1 b2 hb2) φ)‖ ≤
        h * quadraticPerturbationConstant n C L * testH2Norm h φ := by
  apply conjugatedSecondOrderTestFormalAdjoint_norm_bound
    (quadraticPhase K a) (quadraticPhase_contDiff K a) h hh b0 hb0 b1 hb1 b2 hb2
    C L 1 hC hL zero_le_one h0 h1 h1D h2 h2Di h2Dj h2Dji
  · intro i x hx
    exact quadratic_scaled_phase_bound h K L hh hK hsmall hL a i hslab x hx
  · intro i j x hx
    exact quadratic_scaled_phase_derivative_bound h K hh hh1 hK hsmall a i j x


end

end WeightedCalderon.CompactTest
