module
public import OneSidedBoundaryKernelSobolevEstimate
public import production_contract_full.BoundarySymbolComparisonStatements
/-! The original comparison data CONSTRUCT the quantitative one-sided
response on the paper's GIVEN fixed region Gamma0. The comparison form
is fixed before every region, output cutoff and Sobolev order; the true
auxiliary compact cutoff and kernel are constructed, not supplied.
This is a consequence of the accepted exact Corollary 2.2 comparison
contract, preserving every rough H12 input with AE support in Gamma0.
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

def HasOneSidedBoundarySobolevResponse {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (atlas : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (eta : SmoothTest (⊤ : Opens (Space (m+1))))
    (Gamma0 : Set (Space (m+1))) : Prop :=
    letI := smoothBoundaryAtlasToNative D atlas
    ∀ k : ℕ,∃ L : BoundaryData (toSourceDomain D) (2:ℝ) →L[ℝ]
        boundaryIntegerGraph m k (D.carrier : Set (Space (m+1))),
      (∃ C : ℝ,0<C ∧ ∀ F,‖L F‖≤C*‖F‖) ∧
      (∃ C : ℝ,0<C ∧ ∀ f,MemBoundaryH12 D f →
        ‖L (boundaryH12NativeDatum D f)‖≤C*boundaryH12AtlasNorm D atlas f) ∧
      ∀ f,MemBoundaryH12 D f →
        (∀ᵐ x ∂boundarySurfaceMeasure D,
          x∉Gamma0 → boundaryZeroExtension D f x=0) →
        ∀ g,MemBoundaryH12 D g →
          Integrable (fun x =>
            (boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
              (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ) x*
                boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
          B f (cutoffBoundaryValue D eta.toFun g)-
            Bbar f (cutoffBoundaryValue D eta.toFun g)=
            ∫ x,(boundaryIntegerBase m k (D.carrier : Set (Space (m+1)))
              (L (boundaryH12NativeDatum D f)) : Space (m+1)→ℝ) x*
                boundaryZeroExtension D g x ∂boundarySurfaceMeasure D

theorem classical_boundary_comparison_has_one_sided_Sobolev_response {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (O : Set (Space (m+1))) (eta0 : Space (m+1)→ℝ)
    (hB : ∀ atlas : SmoothBoundaryAtlas D,IsBoundedSymmetricBoundaryH12Form D atlas B)
    (hCompare : HasClassicalBoundaryComparison D p gamma a B O eta0)
    (A : MatrixField (m+1)) (hA : SmoothPositiveMatrix univ A)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hMatch : EqOn A (linearizedConductivity p gamma a)
      ((D.carrier : Set (Space (m+1)))∩U)) :
    ∃ Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ,
      IsMatrixBoundaryForm D A Bbar ∧
      ∀ (atlas : SmoothBoundaryAtlas D) (Gamma0 G : Set (Space (m+1))),
        IsOpen G →
        closure Gamma0⊆frontier (D.carrier : Set (Space (m+1))) →
        closure Gamma0⊆G →
        frontier (D.carrier : Set (Space (m+1)))∩G⊆U∩O →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩G,a x≠0) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩G,eta0 x=1) →
        ∀ eta : SmoothTest (⊤ : Opens (Space (m+1))),
          tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆G →
          HasOneSidedBoundarySobolevResponse D atlas B Bbar eta Gamma0 := by
  obtain ⟨Bbar,hBbar,hKernel⟩ := hCompare A hA U hU hMatch
  refine ⟨Bbar,hBbar,?_⟩
  intro atlas Gamma0 G hG hGamma0 hGamma0G hGU hNon hOne eta hEtaG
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
  intro k
  exact exists_one_sided_boundary_kernel_Hk_estimate D atlas B Bbar
    (hB atlas) (hBbar.1 atlas) chi eta K hDiff Gamma0
    (fun x hx => hChi0 (subset_closure hx)) hChiEta k

end PalomarPaper
end
