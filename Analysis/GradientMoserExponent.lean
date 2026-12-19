module

public import PDE.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.Global
public import Mathlib.Tactic

/-! A genuine finite Sobolev gain exponent in every positive dimension.
Reuse: PDEAtlas's exact Sobolev conjugate formula and Mathlib ordered fields.
Author: Codex AI. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

theorem exists_gradient_moser_sobolev_exponent (n : ℕ) (hn : 0 < n) :
    ∃ q : ENNReal, 2 < q ∧
      q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal) := by
  by_cases hn2 : 2 < n
  · have hnR : (2 : ℝ) < n := by exact_mod_cast hn2
    have he := SobolevSpace.Inequalities.pStar_coe (p := (2 : NNReal)) hn (by simpa using hnR)
    have hreal : (2 : ℝ) < (SobolevSpace.Inequalities.pStar n 2 : ℝ) := by
      rw [he]
      norm_num only [NNReal.coe_ofNat]
      exact (lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)).2 (by linarith)
    refine ⟨(SobolevSpace.Inequalities.pStar n 2 : ENNReal), ?_, ?_⟩
    · exact_mod_cast hreal
    · simp only [if_pos hn2, le_refl]
  · refine ⟨4, by norm_num, ?_⟩
    simp only [if_neg hn2]
    norm_num


end WeightedCalderon.CriticalRegularity
