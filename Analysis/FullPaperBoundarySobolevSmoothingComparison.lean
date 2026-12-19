module
public import FullPaperBoundarySymbolInRegularCollar
public import FullPaperQuantitativeBoundaryComparison
/-! Quantitative D028/TeX633--640 from ONLY the original regular-collar
data. One original background and weighted form precede comparison
matrices. A single usual DN form then supplies every fixed-region
one-sided H12->HN bound and both full negative Sobolev extensions.
The full weak-jet carrier is proved exact, not supplied.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem boundary_sobolev_smoothing_comparison :
    BoundarySobolevSmoothingComparison := by
  constructor
  · intro m D A N u
    exact boundaryHN_full_weak_jet_carrier D A N u
  · intro m D hn p hp hne gamma hgamma f hf
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨f0,hf0,hAll⟩ :=
      boundary_symbol_in_regular_collar D hn p hp hne gamma hgamma f hf
    refine ⟨f0,hf0,?_⟩
    intro u a0 hu ht
    obtain ⟨w,hw,hValue,hBranches⟩ := hAll u a0 hu ht
    refine ⟨w,hw,hValue,?_⟩
    by_cases hpGt : 2<p
    · rw [if_pos hpGt] at hBranches ⊢
      obtain ⟨B,hVariation,hCompare⟩ := hBranches
      exact ⟨B,hVariation,classical_comparison_has_quantitative_comparison
        D p gamma (gradient w) B univ (fun _ => 1) hVariation.1 hCompare⟩
    · rw [if_neg hpGt] at hBranches ⊢
      intro O hO delta hdelta hBand eta hEta
      obtain ⟨B,hVariation,hCompare⟩ := hBranches O hO delta hdelta hBand eta hEta
      exact ⟨B,hVariation,classical_comparison_has_quantitative_comparison
        D p gamma (gradient w) B O eta.toFun hVariation.1 hCompare⟩

end PalomarPaper
end
