module

public import PerturbedModel
public import ModelH2Estimate

/-!
# Absorbing the actual conjugated variable-coefficient perturbation

The perturbation constant is independent of K. Choose K first, then
restrict h by hK≤1 and the slab condition. Every norm below is the actual
L2 norm of an actual compact-test differential expression.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem conjugatedPerturbedProductModel_H2_estimate
    (p h K L : ℝ) (hp : 0 < p) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : SmoothTestCoefficients n) (CQ : ℝ) (hCQ : 0 ≤ CQ)
    (hq : TestCoefficientBounds Ω h CQ q)
    (habsorb : 2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L ≤ Real.sqrt K)
    (φ : SmoothTest Ω) :
    (h * Real.sqrt K) * testH2Norm h φ ≤ 2 * modelH2EstimateConstant n p κ C *
      ‖toL2 (conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ)‖ := by
  have hC0 := (modelH2EstimateConstant_pos n p κ C hp hκ hC).le
  have hN : 0 ≤ testH2Norm h φ :=
    (norm_nonneg (toL2 φ)).trans (toL2_norm_le_testH2Norm h φ)
  have hmodel := model_adjoint_H2_estimate p h K L hp hh hK hKsmall hslabsmall
    a b hab hslab k hk κ C hκ hC hlower hupper φ
  have hpert := conjugatedPerturbation_bound h K L CQ hh hh1
    (zero_le_one.trans hK) hKsmall hL a hslab q hCQ hq φ
  have htriangle :
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ ≤
        ‖toL2 (conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ)‖ +
        ‖toL2 (exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
          (q.formalAdjoint h) φ)‖ := by
    rw [conjugatedPerturbedProductModelAdjoint_apply p h K a b hab k hk q φ]
    simpa only [map_add, add_sub_cancel_right] using!
      norm_sub_le
        (toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ) +
          toL2 (exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
            (q.formalAdjoint h) φ))
        (toL2 (exponentialConjugation (quadraticPhase K a) (quadraticPhase_contDiff K a)
            (q.formalAdjoint h) φ))
  have hbudget := hmodel.trans
    (mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add le_rfl hpert)) hC0)
  have hsmall := mul_nonneg (sub_nonneg.mpr habsorb) (mul_nonneg hh hN)
  nlinarith only [hbudget, hsmall]

def perturbedL2InverseConstant (n : ℕ) (p h K κ C : ℝ) : ℝ :=
  (2 * modelH2EstimateConstant n p κ C) / (h * Real.sqrt K)

theorem perturbedL2InverseConstant_pos (p h K κ C : ℝ)
    (hp : 0 < p) (hh : 0 < h) (hK : 0 < K) (hκ : 0 < κ) (hC : 0 ≤ C) :
    0 < perturbedL2InverseConstant n p h K κ C := by
  unfold perturbedL2InverseConstant
  exact div_pos (mul_pos (by norm_num) (modelH2EstimateConstant_pos n p κ C hp hκ hC))
    (mul_pos hh (Real.sqrt_pos.mpr hK))

theorem conjugatedPerturbedProductModel_L2_test_bound
    (p h K L : ℝ) (hp : 0 < p) (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : SmoothTestCoefficients n) (CQ : ℝ) (hCQ : 0 ≤ CQ)
    (hq : TestCoefficientBounds Ω h CQ q)
    (habsorb : 2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L ≤ Real.sqrt K)
    (φ : SmoothTest Ω) :
    ‖toL2 φ‖ ≤ perturbedL2InverseConstant n p h K κ C *
      ‖toL2 (conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ)‖ := by
  have hs : 0 < h * Real.sqrt K :=
    mul_pos hh (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hK))
  have hc := conjugatedPerturbedProductModel_H2_estimate p h K L hp hh.le hh1 hL
    hK hKsmall hslabsmall a b hab hslab k hk κ C hκ hC hlower hupper q CQ hCQ hq habsorb φ
  calc
    ‖toL2 φ‖ ≤ testH2Norm h φ := toL2_norm_le_testH2Norm h φ
    _ = (h * Real.sqrt K)⁻¹ * ((h * Real.sqrt K) * testH2Norm h φ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ (h * Real.sqrt K)⁻¹ * (2 * modelH2EstimateConstant n p κ C *
        ‖toL2 (conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ)‖) :=
      mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hs.le)
    _ = _ := by
      unfold perturbedL2InverseConstant
      ring


end

end WeightedCalderon.CompactTest
