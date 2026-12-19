module
public import FullPaperSecondVariation
public import FullPaperC1GradientContinuity
public import FullPaperSuperquadraticBoundarySymbolComparison
public import FullPaperSingularBoundarySymbolComparison
/-! Literal Corollary 2.2 in every n>=2 and both strict p ranges.
The SAME original background and variational form precede ANY matching
comparison matrix. All rough kernels and full common operator symbols
are constructed; no analytic conclusion is a caller certificate. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem boundary_symbol_in_regular_collar : BoundarySymbolInRegularCollar := by
  intro m D hn p hp hne gamma hgamma f hf
  obtain ⟨f0,hf0,hAll⟩ := second_variation.2 D hn p hp hne gamma hgamma f hf
  refine ⟨f0,hf0,?_⟩
  intro u a0 hu ht
  obtain ⟨w,hw,hValue,hVariation⟩ := hAll u a0 hu ht
  refine ⟨w,hw,hValue,?_⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  have ha : ContinuousOn (gradient w) (closure (D.carrier : Set (Space (m+1)))) :=
    (continuous_gradient_of_contDiff_one w hw.1).continuousOn
  by_cases hpGt : 2<p
  · rw [if_pos hpGt] at hVariation ⊢
    obtain ⟨B,hB⟩ := hVariation
    exact ⟨B,hB,superquadratic_variation_has_classical_boundary_comparison
      D hpGt gamma (gradient w) hgamma ha f0.toFun B hB⟩
  · rw [if_neg hpGt] at hVariation ⊢
    have hpLt : p<2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact (hpGt h).elim
    intro O hO delta hdelta hBand eta hEtaSupp
    obtain ⟨B,hB⟩ := hVariation.1 O hO delta hdelta hBand eta hEtaSupp
    exact ⟨B,hB,singular_variation_has_classical_boundary_comparison
      D hp hpLt gamma (gradient w) hgamma ha f0.toFun O hO eta.toFun B hB⟩

end PalomarPaper
end
