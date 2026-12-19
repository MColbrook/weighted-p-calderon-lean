module

public import PerturbedModelEstimate

/-! Explicit, noncircular choices of K and the admissible positive h interval. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem

noncomputable section

def perturbationChoiceK (n : ℕ) (p κ C CQ L : ℝ) : ℝ :=
  (1 + 2 * modelH2EstimateConstant n p κ C * quadraticPerturbationConstant n CQ L) ^ 2

def conjugationStep (p K L : ℝ) : ℝ :=
  min 1 (min K⁻¹ (p / (4 * K * (L + 1))))

theorem perturbationChoiceK_properties (n : ℕ) (p κ C CQ L : ℝ)
    (hp : 0 < p) (hκ : 0 < κ) (hC : 0 ≤ C) (hCQ : 0 ≤ CQ) (hL : 0 ≤ L) :
    1 ≤ perturbationChoiceK n p κ C CQ L ∧
      2 * modelH2EstimateConstant n p κ C * quadraticPerturbationConstant n CQ L ≤
        Real.sqrt (perturbationChoiceK n p κ C CQ L) := by
  have hC0 := (modelH2EstimateConstant_pos n p κ C hp hκ hC).le
  have hQ := quadraticPerturbationConstant_nonneg (n := n) CQ L hCQ hL
  have hb : 0 ≤ 2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L := by positivity
  constructor
  · unfold perturbationChoiceK
    nlinarith only [hb, sq_nonneg (2 * modelH2EstimateConstant n p κ C *
      quadraticPerturbationConstant n CQ L)]
  · unfold perturbationChoiceK
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤
      1 + 2 * modelH2EstimateConstant n p κ C * quadraticPerturbationConstant n CQ L)]
    linarith

theorem conjugationStep_pos (p K L : ℝ) (hp : 0 < p) (hK : 0 < K) (hL : 0 ≤ L) :
    0 < conjugationStep p K L := by
  unfold conjugationStep
  exact lt_min zero_lt_one (lt_min (inv_pos.mpr hK)
    (div_pos hp (by positivity)))

theorem conjugationStep_properties (p h K L : ℝ)
    (hp : 0 < p) (hh : 0 ≤ h) (hK : 0 < K) (hL : 0 ≤ L)
    (hstep : h ≤ conjugationStep p K L) :
    h ≤ 1 ∧ h * K ≤ 1 ∧ h * K * L ≤ p / 4 := by
  have hh1 : h ≤ 1 := hstep.trans (min_le_left _ _)
  have htail : h ≤ min K⁻¹ (p / (4 * K * (L + 1))) :=
    hstep.trans (min_le_right _ _)
  have hhK : h ≤ K⁻¹ := htail.trans (min_le_left _ _)
  have hhfrac : h ≤ p / (4 * K * (L + 1)) := htail.trans (min_le_right _ _)
  have hbK : h * K ≤ 1 := by
    calc
      _ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_right hhK hK.le
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have hden : 0 < 4 * K * (L + 1) := by positivity
  have hfrac := (le_div_iff₀ hden).mp hhfrac
  have hbL : h * K * L ≤ p / 4 := by
    have hplus : h * K * (L + 1) ≤ p / 4 := by nlinarith only [hfrac]
    calc
      _ ≤ h * K * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh hK.le)
      _ ≤ _ := hplus
  exact ⟨hh1, hbK, hbL⟩

theorem exists_conjugation_parameters (n : ℕ) (p κ C CQ L : ℝ)
    (hp : 0 < p) (hκ : 0 < κ) (hC : 0 ≤ C) (hCQ : 0 ≤ CQ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧
      2 * modelH2EstimateConstant n p κ C * quadraticPerturbationConstant n CQ L ≤
        Real.sqrt K ∧
      ∃ h0 : ℝ, 0 < h0 ∧
        ∀ h : ℝ, 0 < h → h ≤ h0 →
          h ≤ 1 ∧ h * K ≤ 1 ∧ h * K * L ≤ p / 4 := by
  let K := perturbationChoiceK n p κ C CQ L
  have hprops := perturbationChoiceK_properties n p κ C CQ L hp hκ hC hCQ hL
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hprops.1
  refine ⟨K, hprops.1, hprops.2, conjugationStep p K L,
    conjugationStep_pos p K L hp hK hL, ?_⟩
  intro h hh hstep
  exact conjugationStep_properties p h K L hp hh.le hK hL hstep


end

end WeightedCalderon.CompactTest
