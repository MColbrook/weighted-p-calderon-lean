module
public import ActualFlatLinearClosedGradientSameExponent
import Mathlib.Tactic
/-! The numerical exponent needed by the actual sharp flat theorem exists
in EVERY positive dimension. The high-dimensional branch uses the
literal pinned pStar=n*2/(n-2), and the low-dimensional branch uses4.
All bounds are kernel-checked exact inequalities. Codex AI;
PDEAtlas pStar_coe and Mathlib dense-order/cast algebra reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open SobolevSpace
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem exists_actual_sharp_flat_admissible_q (m : ℕ) :
    ∃ q : ℝ≥0∞,2<q ∧
      q≤(if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0) := by
  by_cases hn : 2 < m+1
  · have hnR : (2:ℝ)<(m+1:ℕ) := by exact_mod_cast hn
    have hStrict : (2:ℝ)<(Inequalities.pStar (m+1) 2 : ℝ) := by
      rw [Inequalities.pStar_coe (n := m+1) (p := 2) (Nat.succ_pos m)
        (by exact_mod_cast hn)]
      norm_num only [NNReal.coe_ofNat]
      apply (lt_div_iff₀ (sub_pos.mpr hnR)).mpr
      nlinarith
    have hStrictNN : (2:ℝ≥0)<Inequalities.pStar (m+1) 2 := by
      exact_mod_cast hStrict
    obtain ⟨q,hq0,hq1⟩ := exists_between hStrictNN
    refine ⟨(q:ℝ≥0∞),?_,?_⟩
    · exact_mod_cast hq0
    · simp only [if_pos hn]
      exact_mod_cast hq1.le
  · refine ⟨3,by norm_num,?_⟩
    simp only [if_neg hn]
    norm_num

end WeightedCalderon.CriticalRegularity
