module
public import FullPaperNormalJetGreenComparisonSuperquadratic
public import FullPaperNormalJetGreenComparisonSingular
/-! GENERAL Theorem 4.2 from one given genuine original inward-normal family,
its full matching jets, and the SAME preceding-type full rough boundary form.
All collar, enlarged form/inverse, joined-room canonical source and kernel data
are constructed. The two strict exponent ranges retain their exact native spaces.
Codex AI; attributed geometry, Sobolev, variational and Green parents reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem normal_jet_green_comparison : NormalJetGreenComparison := by
  intro m D hn p hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂
    B hB₁ hB₂ F hJets
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : NeZero (m+1) := ⟨by omega⟩
  letI : Fact (1≤ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hp)⟩
  rcases lt_or_gt_of_ne hp2 with hSing | hSuper
  · exact normal_jet_green_comparison_singular D hn hp hSing
      γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂ B hB₁ hB₂ F hJets
  · exact normal_jet_green_comparison_superquadratic D hn hSuper
      γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂ B hB₁ hB₂ F hJets
end PalomarPaper
