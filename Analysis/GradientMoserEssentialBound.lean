module

public import GradientMoserMoment
public import LpAsymptoticMomentBound

/-!
# Actual essential gradient bound from proved normalized weighted energies

The literal finite gradient moments are constructed from the relative
powers. The factor involving the finite domain measure tends to one as
moments tend to infinity. The final bound is sqrt(2)*A^(1/(2*beta)),
beta=min(1,p/2), with no original-regularization constant. The PDE sequence
construction supplies the explicit energy hypotheses of this analytic lemma.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem ae_gradient_bound_of_normalized_moser_energies [IsFiniteMeasure μ]
    (p ε L χ A : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (hχ : 1 < χ) (hA : 0 < A) {G : α → E} (hG : AEStronglyMeasurable G μ)
    (e : ℕ → ℝ) (he : ∀ j, 1 ≤ e j)
    (hroot : ∀ j, (e j) ^ ((χ ^ j)⁻¹) ≤ A)
    (hsize : ∀ j, Integrable (fun x => normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (G x)) μ)
    (hbudget : ∀ j, (∫ x, normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (G x) ∂μ) ≤ e j) :
    ∀ᵐ x ∂μ, ‖G x‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * A ^ ((2 * cappedIterationBaseExponent p)⁻¹) := by
  let β := cappedIterationBaseExponent p
  let P := fun j => gradientMoserPower p χ j + 2 * β
  let c := cappedIterationLowerConstant p
  let K := μ.real univ + c⁻¹
  let H := A ^ ((2 * β)⁻¹)
  let M := (2 : ℝ) ^ (1 / 2 : ℝ) * H
  have hβ : 0 < β := cappedIterationBaseExponent_pos p hp
  have hc : 0 < c := cappedIterationLowerConstant_pos p
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hK : 0 < K := by dsimp [K]; positivity
  have hP (j) : 0 < P j := by
    rw [show P j = 2 * β * χ ^ j from gradientMoserPower_add_base p χ j]
    positivity
  have hPtop : Tendsto P atTop atTop := tendsto_gradient_moser_moment_exponent p χ hp hχ
  have hE (j) : 0 < e j := zero_lt_one.trans_le (he j)
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have h2p (j) : 1 ≤ (2 : ℝ) ^ (P j / 2) := Real.one_le_rpow (by norm_num) (by have hh := hP j; linarith)
  have hmem (j) : MemLp G (ENNReal.ofReal (P j)) μ := by
    obtain ⟨hi, _⟩ := integrable_gradient_moment_of_relative_size p ε L (gradientMoserPower p χ j) hp hε hε1 hL
      (gradientMoserPower_nonneg p χ hp hχ.le j) hG (hsize j)
    apply (integrable_norm_rpow_iff hG (ENNReal.ofReal_ne_zero_iff.mpr (hP j)) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal (hP j).le, P, β] using! hi
  have hnorm (j) : (eLpNorm G (ENNReal.ofReal (P j)) μ).toReal ≤ K ^ ((P j)⁻¹) * M := by
    obtain ⟨_, hi⟩ := integrable_gradient_moment_of_relative_size p ε L (gradientMoserPower p χ j) hp hε hε1 hL
      (gradientMoserPower_nonneg p χ hp hχ.le j) hG (hsize j)
    have hsize0 : 0 ≤ ∫ x, normalizedCappedPowerSize p ε L (gradientMoserPower p χ j) (G x) ∂μ :=
      integral_nonneg (fun x => normalizedCappedPowerSize_nonneg p ε L _ hε
        (lt_of_lt_of_le (by norm_num) hL) _)
    have hcoeff : 0 ≤ (2 : ℝ) ^ (P j / 2) / c := by positivity
    have hb := hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbudget j) hcoeff))
    change (∫ x, ‖G x‖ ^ P j ∂μ) ≤ μ.real univ + ((2 : ℝ) ^ (P j / 2) / c) * e j at hb
    have h2e : 1 ≤ (2 : ℝ) ^ (P j / 2) * e j := by nlinarith only [h2p j, he j, mul_nonneg (sub_nonneg.mpr (h2p j)) (zero_le_one.trans (he j))]
    have hvol := mul_le_mul_of_nonneg_left h2e hμ
    have hb' : (∫ x, ‖G x‖ ^ P j ∂μ) ≤ K * (2 : ℝ) ^ (P j / 2) * e j := by
      calc
        _ ≤ μ.real univ + ((2 : ℝ) ^ (P j / 2) / c) * e j := hb
        _ ≤ μ.real univ * ((2 : ℝ) ^ (P j / 2) * e j) + ((2 : ℝ) ^ (P j / 2) / c) * e j :=
          add_le_add (by simpa only [mul_one] using hvol) le_rfl
        _ = _ := by dsimp [K]; ring
    have hI0 : 0 ≤ ∫ x, ‖G x‖ ^ P j ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hnormEq : (eLpNorm G (ENNReal.ofReal (P j)) μ).toReal = (∫ x, ‖G x‖ ^ P j ∂μ) ^ ((P j)⁻¹) := by
      rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr (hP j)) ENNReal.ofReal_ne_top (hmem j)]
      simp only [ENNReal.toReal_ofReal (hP j).le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
    have hbpow := Real.rpow_le_rpow hI0 hb' (inv_nonneg.mpr (hP j).le)
    rw [Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _)) (hE j).le,
      Real.mul_rpow hK.le (Real.rpow_nonneg (by norm_num) _)] at hbpow
    have htwo : ((2 : ℝ) ^ (P j / 2)) ^ ((P j)⁻¹) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp [(hP j).ne']
    have heroot : (e j) ^ ((P j)⁻¹) ≤ H := by
      have heq : (P j)⁻¹ = (χ ^ j)⁻¹ * (2 * β)⁻¹ := by
        rw [show P j = 2 * β * χ ^ j from gradientMoserPower_add_base p χ j]
        field_simp [hβ.ne', (pow_pos hχ0 j).ne']
        <;> ring
      rw [heq, Real.rpow_mul (hE j).le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (hE j).le _) (hroot j) (by positivity)
    rw [htwo] at hbpow
    rw [hnormEq]
    refine hbpow.trans ?_
    have hh := mul_le_mul_of_nonneg_left heroot
      (show 0 ≤ K ^ ((P j)⁻¹) * (2 : ℝ) ^ (1 / 2 : ℝ) from
        mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (by norm_num) _))
    exact hh.trans_eq (by dsimp [M]; ring)
  have hinv : Tendsto (fun j => (P j)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hPtop
  have hKpow : Tendsto (fun j => K ^ ((P j)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := K)).rpow hinv (Or.inl hK.ne')
  have hlim : Tendsto (fun j => K ^ ((P j)⁻¹) * M) atTop (𝓝 M) := by
    simpa only [one_mul] using hKpow.mul_const M
  have hM : 0 ≤ M := by dsimp [M, H]; positivity
  exact ae_norm_le_of_asymptotic_finite_moments μ G P hP hPtop (fun j => K ^ ((P j)⁻¹) * M)
    M hM hlim hmem hnorm


end WeightedCalderon.CriticalRegularity
