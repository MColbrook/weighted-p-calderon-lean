module

public import PerturbedL2Inverse
public import TestConjugationCoercivity
public import QuadraticWeightBounds

/-!
# An actual right inverse for P_h itself

The quadratic weight is eliminated on the actual test domain using proved
bounds exp(ψ)≤1 and exp(-ψ)≤exp(K L²/2). The resulting operator acts on the
literal L2(U), solves P_h u=f distributionally, and has uniform O(h^-1)
norm. No Sobolev regularity of its output is assumed here.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def originalL2InverseConstant (n : ℕ) (p h K κ C L : ℝ) : ℝ :=
  perturbedL2InverseConstant n p h K κ C * quadraticWeightCost K L

theorem perturbedProductModel_original_test_bound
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
    ‖toL2 φ‖ ≤ originalL2InverseConstant n p h K κ C L *
      ‖toL2 (perturbedProductModelFormalAdjoint p h a b k hk q φ)‖ := by
  have hc := (perturbedL2InverseConstant_pos (n := n) p h K κ C hp hh
    (lt_of_lt_of_le zero_lt_one hK) hκ hC).le
  have hconj := conjugatedPerturbedProductModel_L2_test_bound p h K L hp hh hh1 hL
    hK hKsmall hslabsmall a b hab hslab k hk κ C hκ hC hlower hupper q CQ hCQ hq habsorb
  have ht := exponentialConjugation_coercivity_transfer
    (quadraticPhase K a) (quadraticPhase_contDiff K a)
    (perturbedProductModelFormalAdjoint p h a b k hk q)
    1 (quadraticWeightCost K L) (perturbedL2InverseConstant n p h K κ C)
    zero_le_one (quadraticWeightCost_pos K L).le hc
    (fun x hx => quadraticWeight_bound K (zero_le_one.trans hK) a x)
    (quadraticInverseWeight_bound K L (zero_le_one.trans hK) hL a hslab)
    hconj φ
  simpa only [one_mul, originalL2InverseConstant] using! ht

def productL2RightInverse (p h : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (q : SmoothTestCoefficients n) :
    LocalL2 Ω →L[ℝ] LocalL2 Ω :=
  localDualRightInverse (perturbedProductModelFormalAdjoint p h a b k hk q)

theorem productL2RightInverse_spec
    (p h K L : ℝ) (hp : 0 < p) (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hKsmall : h * K ≤ 1) (hslabsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : SmoothTestCoefficients n) (CQ : ℝ) (hCQ : 0 ≤ CQ)
    (hq : TestCoefficientBounds Ω h CQ q)
    (habsorb : 2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L ≤ Real.sqrt K) :
    ‖productL2RightInverse (Ω := Ω) p h a b k hk q‖ ≤
      originalL2InverseConstant n p h K κ C L ∧
    ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
      (∫ x, productL2RightInverse p h a b k hk q f x *
        perturbedProductModelFormalAdjoint p h a b k hk q φ x
        ∂volume.restrict (Ω : Set (Space n))) =
          ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  have hb := perturbedProductModel_original_test_bound p h K L hp hh hh1 hL
    hK hKsmall hslabsmall a b hab hslab k hk κ C hκ hC hlower hupper q CQ hCQ hq habsorb
  have hc : 0 ≤ originalL2InverseConstant n p h K κ C L :=
    (mul_pos (perturbedL2InverseConstant_pos (n := n) p h K κ C hp hh
      (lt_of_lt_of_le zero_lt_one hK) hκ hC) (quadraticWeightCost_pos K L)).le
  refine ⟨localDualRightInverse_opNorm_le _ _ hc hb, ?_⟩
  intro f φ
  exact localDualRightInverse_integral _ _ hb f φ

theorem exists_uniform_L2_rightInverse
    (p L : ℝ) (hp : 0 < p) (hL : 0 ≤ L)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hlower : ∀ s, κ ≤ k s) (hupper : ∀ s, |k s| ≤ C)
    (q : ℝ → SmoothTestCoefficients n)
    (CQ hfamily : ℝ) (hCQ : 0 ≤ CQ) (hfamily_pos : 0 < hfamily)
    (hQ : ∀ h : ℝ, 0 < h → h ≤ hfamily → TestCoefficientBounds Ω h CQ (q h)) :
    ∃ (h0 CI : ℝ), 0 < h0 ∧ h0 ≤ hfamily ∧ 0 < CI ∧
      ∃ R : ℝ → (LocalL2 Ω →L[ℝ] LocalL2 Ω),
        ∀ h : ℝ, 0 < h → h ≤ h0 →
          ‖R h‖ ≤ CI / h ∧
          ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
            (∫ x, R h f x * perturbedProductModelFormalAdjoint p h a b k hk (q h) φ x
              ∂volume.restrict (Ω : Set (Space n))) =
                ∫ x, f x * φ x ∂volume.restrict (Ω : Set (Space n)) := by
  let K := perturbationChoiceK n p κ C CQ L
  have hKprops := perturbationChoiceK_properties n p κ C CQ L hp hκ hC hCQ hL
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hKprops.1
  let h0 := min hfamily (conjugationStep p K L)
  let CI := ((2 * modelH2EstimateConstant n p κ C) / Real.sqrt K) * quadraticWeightCost K L
  have hCI : 0 < CI := mul_pos
    (div_pos (mul_pos (by norm_num) (modelH2EstimateConstant_pos n p κ C hp hκ hC))
      (Real.sqrt_pos.mpr hKpos)) (quadraticWeightCost_pos K L)
  refine ⟨h0, CI, lt_min hfamily_pos (conjugationStep_pos p K L hp hKpos hL),
    min_le_left _ _, hCI, (fun h => productL2RightInverse p h a b k hk (q h)), ?_⟩
  intro h hh hh0
  have hparams := conjugationStep_properties p h K L hp hh.le hKpos hL
    (hh0.trans (min_le_right _ _))
  have hs := productL2RightInverse_spec p h K L hp hh hparams.1 hL
    hKprops.1 hparams.2.1 hparams.2.2 a b hab hslab k hk κ C hκ hC hlower hupper
    (q h) CQ hCQ (hQ h hh (hh0.trans (min_le_left _ _))) hKprops.2
  have hconst : originalL2InverseConstant n p h K κ C L = CI / h := by
    dsimp [originalL2InverseConstant, perturbedL2InverseConstant, CI]
    ring
  exact ⟨hs.1.trans_eq hconst, hs.2⟩


end

end WeightedCalderon.CompactTest
