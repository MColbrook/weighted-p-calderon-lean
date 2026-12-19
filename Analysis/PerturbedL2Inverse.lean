module

public import LocalTestDuality
public import ConjugationParameters

/-!
# An actual L2 right inverse for the perturbed differential operator

This is a constructed bounded linear map on the literal L2(U). Its weak
equation uses the actual conjugated formal adjoint. The uniform family
theorem chooses K before h0 and proves the precise O(h^-1) bound.
Interior Sobolev regularity and the nonlinear fixed point are separate.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def perturbedProductModelL2RightInverse (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    LocalL2 Ω →L[ℝ] LocalL2 Ω :=
  localDualRightInverse (conjugatedPerturbedProductModelAdjoint p h K a b k hk q)

theorem perturbedProductModelL2RightInverse_spec
    (p h K L : ℝ) (hp : 0 < p) (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : SmoothTestCoefficients n) (CQ : ℝ) (hCQ : 0 ≤ CQ)
    (hq : TestCoefficientBounds Ω h CQ q)
    (habsorb : 2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L ≤ Real.sqrt K) :
    ‖perturbedProductModelL2RightInverse (Ω := Ω) p h K a b k hk q‖ ≤
      perturbedL2InverseConstant n p h K κ C ∧
    ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
      (∫ x, perturbedProductModelL2RightInverse p h K a b k hk q f x *
        conjugatedPerturbedProductModelAdjoint p h K a b k hk q φ x
        ∂volume.restrict (Ω : Set (Space n))) =
          ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  have hb := conjugatedPerturbedProductModel_L2_test_bound p h K L hp hh hh1 hL
    hK hKsmall hslabsmall a b hab hslab k hk κ C hκ hC hlower hupper q CQ hCQ hq habsorb
  have hc := (perturbedL2InverseConstant_pos (n := n) p h K κ C hp hh
    (lt_of_lt_of_le zero_lt_one hK) hκ hC).le
  refine ⟨localDualRightInverse_opNorm_le _ _ hc hb, ?_⟩
  intro f φ
  exact localDualRightInverse_integral _ _ hb f φ

theorem exists_uniform_conjugated_L2_rightInverse
    (p L : ℝ) (hp : 0 < p) (hL : 0 ≤ L)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : ℝ → SmoothTestCoefficients n)
    (CQ hfamily : ℝ) (hCQ : 0 ≤ CQ) (hfamily_pos : 0 < hfamily)
    (hQ : ∀ h : ℝ, 0 < h → h ≤ hfamily → TestCoefficientBounds Ω h CQ (q h)) :
    ∃ (K h0 CI : ℝ), 1 ≤ K ∧ 0 < h0 ∧ h0 ≤ hfamily ∧ 0 < CI ∧
      ∃ R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω),
        ∀ h : ℝ, 0 < h → h ≤ h0 →
          ‖R h‖ ≤ CI / h ∧
          ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
            (∫ x, R h f x *
              conjugatedPerturbedProductModelAdjoint p h K a b k hk (q h) φ x
              ∂volume.restrict (Ω : Set (Space n))) =
                ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  let K := perturbationChoiceK n p κ C CQ L
  have hKprops := perturbationChoiceK_properties n p κ C CQ L hp hκ hC hCQ hL
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hKprops.1
  let h0 := min hfamily (conjugationStep p K L)
  let CI := (2 * modelH2EstimateConstant n p κ C) / Real.sqrt K
  have hCI : 0 < CI := div_pos
    (mul_pos (by norm_num) (modelH2EstimateConstant_pos n p κ C hp hκ hC))
    (Real.sqrt_pos.mpr hKpos)
  refine ⟨K, h0, CI, hKprops.1,
    lt_min hfamily_pos (conjugationStep_pos p K L hp hKpos hL),
    min_le_left _ _, hCI,
    (fun h => perturbedProductModelL2RightInverse p h K a b k hk (q h)), ?_⟩
  intro h hh hh0
  have hstep := hh0.trans (min_le_right _ _)
  have hparams := conjugationStep_properties p h K L hp hh.le hKpos hL hstep
  have hcoef := hQ h hh (hh0.trans (min_le_left _ _))
  have hs := perturbedProductModelL2RightInverse_spec p h K L hp hh hparams.1 hL
    hKprops.1 hparams.2.1 hparams.2.2 a b hab hslab k hk κ C hκ hC hlower hupper
    (q h) CQ hCQ hcoef hKprops.2
  have hconst : perturbedL2InverseConstant n p h K κ C = CI / h := by
    dsimp [perturbedL2InverseConstant, CI]
    ring
  exact ⟨hs.1.trans_eq hconst, hs.2⟩


end

end WeightedCalderon.CompactTest
