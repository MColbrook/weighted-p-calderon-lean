module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.Exponents

/-!
# Actual Holder products for derivative-order exponents

The exponent 2k/a combines with 2k/b into 2k/(a+b), including infinity
at zero orders. Finite products retain their actual MemLp assertion and
a uniform bound depending only on the number of factors. Multiplication
uses Mathlib's proved continuous-bilinear Holder inequality.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory SobolevSpace.GagliardoNirenberg
open scoped ENNReal

noncomputable section

def scalarProductHolderConstant : ℝ :=
  1 + ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖

theorem scalarProductHolderConstant_nonneg : 0 ≤ scalarProductHolderConstant := by
  unfold scalarProductHolderConstant
  positivity

theorem derivativeExponent_add_holder (k a b : ℕ) :
    ENNReal.HolderTriple (derivativeExponent k a) (derivativeExponent k b)
      (derivativeExponent k (a + b)) := by
  constructor
  simp only [derivativeExponent, inv_inv]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  ring

theorem lpNorm_actual_scalar_product_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : X → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => f x * g x) r μ ∧
      lpNorm (fun x => f x * g x) r μ ≤
        scalarProductHolderConstant * lpNorm f p μ * lpNorm g q μ := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hm : MemLp (fun x => f x * g x) r μ :=
    B.memLp_of_bilin r hf hg
  have he := eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r) (μ := μ) B
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hfin : ‖B‖ₑ * eLpNorm f p μ * eLpNorm g q μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top enorm_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top
  have hb : lpNorm (fun x => f x * g x) r μ ≤ ‖B‖ * lpNorm f p μ * lpNorm g q μ := by
    simpa only [B, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ENNReal.toReal_mul, toReal_enorm, toReal_eLpNorm] using ENNReal.toReal_mono hfin he
  refine ⟨hm, hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  dsimp [scalarProductHolderConstant, B]
  linarith

theorem actual_derivativeExponent_product_bound
    {X ι : Type*} [MeasurableSpace X] [DecidableEq ι] {μ : Measure X}
    (k : ℕ) (s : Finset ι) (a : ι → ℕ) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) (derivativeExponent k (a i)) μ) :
    MemLp (fun x => ∏ i ∈ s, f i x) (derivativeExponent k (∑ i ∈ s, a i)) μ ∧
      lpNorm (fun x => ∏ i ∈ s, f i x) (derivativeExponent k (∑ i ∈ s, a i)) μ ≤
        scalarProductHolderConstant ^ s.card * ∏ i ∈ s, lpNorm (f i) (derivativeExponent k (a i)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Finset.card_empty,
      pow_zero, one_mul, derivativeExponent_zero]
    constructor
    · exact memLp_top_of_bound aestronglyMeasurable_const 1 (by simp)
    · by_cases hμ : μ = 0
      · simp [hμ]
      · change lpNorm (1 : X → ℝ) ∞ μ ≤ 1
        rw [lpNorm_one (by simp) hμ]
        simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, MemLp (f j) (derivativeExponent k (a j)) μ :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsm, hsn⟩ := ih hfs
    letI := derivativeExponent_add_holder k (a i) (∑ j ∈ s, a j)
    obtain ⟨hm, hn⟩ := lpNorm_actual_scalar_product_le
      (r := derivativeExponent k (a i + ∑ j ∈ s, a j)) hfi hsm
    simp only [Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi]
    refine ⟨hm, hn.trans ?_⟩
    calc
      _ ≤ scalarProductHolderConstant * lpNorm (f i) (derivativeExponent k (a i)) μ *
          (scalarProductHolderConstant ^ s.card *
            ∏ j ∈ s, lpNorm (f j) (derivativeExponent k (a j)) μ) :=
        mul_le_mul_of_nonneg_left hsn
          (mul_nonneg scalarProductHolderConstant_nonneg lpNorm_nonneg)
      _ = _ := by rw [pow_succ]; ring


end

end WeightedCalderon.Nonlinear
