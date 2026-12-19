module
public import production_contract_full.BoundarySobolevComparisonStatements
public import FullPaperOneSidedBoundaryHNResponse
public import FullPaperLocalizedBoundarySobolevExtensions
/-! ONE genuine comparison form supplies the fixed-region one-sided
estimate and BOTH quantitative localized extensions. The SAME Bbar is
chosen before every region/cutoff/order; kernels and auxiliary cutoffs
are constructed from the accepted exact classical comparison.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.BoundarySobolev
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1≤ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

theorem classical_comparison_has_quantitative_comparison {m : ℕ} [NeZero m]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (O : Set (Space (m+1))) (eta0 : Space (m+1)→ℝ)
    (hB : ∀ atlas : SmoothBoundaryAtlas D,IsBoundedSymmetricBoundaryH12Form D atlas B)
    (hCompare : HasClassicalBoundaryComparison D p gamma a B O eta0) :
    HasQuantitativeBoundaryComparison D p gamma a B O eta0 := by
  refine ⟨hCompare,?_⟩
  intro A hA U hU hMatch
  obtain ⟨Bbar,hBbar,hKernel⟩ := hCompare A hA U hU hMatch
  refine ⟨Bbar,hBbar,?_,?_⟩
  · intro atlas Gamma0 G hG hGamma0 hGamma0G hGU hNon hOne eta hEtaG
    obtain ⟨chi,hChiG,hChi0,hChiEta⟩ :=
      exists_auxiliary_cutoff_for_fixed_boundary_region
        D Gamma0 G hG hGamma0 hGamma0G eta hEtaG
    have hChiRegion :
        frontier (D.carrier : Set (Space (m+1)))∩tsupport chi.toFun⊆U∩O := by
      intro x hx
      exact hGU ⟨hx.1,hChiG hx.2⟩
    obtain ⟨K,hK,hKc,hDiff,hSymbols⟩ := hKernel chi hChiRegion
      (fun x hx => hNon x ⟨hx.1,hChiG hx.2⟩)
      (fun x hx => hOne x ⟨hx.1,hChiG hx.2⟩)
    apply one_sided_boundary_HN_response_of_native D atlas B Bbar eta Gamma0
    intro k
    exact exists_one_sided_boundary_kernel_Hk_estimate D atlas B Bbar
      (hB atlas) (hBbar.1 atlas) chi eta K hDiff Gamma0
      (fun x hx => hChi0 (subset_closure hx)) hChiEta k
  · intro atlas eta hRegion hNon hOne
    obtain ⟨K,hK,hKc,hDiff,hSymbols⟩ := hKernel eta hRegion hNon hOne
    exact localized_boundary_Sobolev_extensions_of_smooth_kernel
      D atlas B Bbar (hB atlas) (hBbar.1 atlas) eta K hDiff

end PalomarPaper
end
