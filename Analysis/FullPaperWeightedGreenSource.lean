module
public import FullPaperCanonicalSuperquadraticSourceReadout
public import FullPaperCanonicalSingularMatrixSourceProperties
public import FullPaperOriginalGradientRegularityBridge
/-! Full matrix/Lebesgue Theorem 4.1, including dimension two.
Original weak data yield smoothness on the actual boundary-joined regular
set. The genuine canonical source, all rough readouts, both full joint LF laws
and the entire-room smooth Dirichlet correction are then constructed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem weighted_green_source : WeightedGreenSource := by
  intro m D hn p hp hne gamma f0 u a hgamma hf0 hu ht ha Gamma hGamma hNon
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  let R := boundaryJoinedRegularOpen D a ha Gamma
  have hRreg : (R : Set (Space (m+1))) ⊆
      (D.carrier : Set (Space (m+1))) ∩ {x | a x≠0} :=
    Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Gamma
  have haR : ContDiffOn ℝ ∞ a (R : Set (Space (m+1))) :=
    original_gradient_smooth_on_regular_open D hn p hp gamma hgamma
      f0 hf0 u a hu ht ha R R.isOpen hRreg
  by_cases hgt : 2 < p
  · let G := continuousSuperquadraticGreenKernel (toSourceDomain D)
      hgt gamma a hgamma ha Gamma hGamma hNon haR
    refine ⟨R,G,rfl,
      canonical_superquadratic_matrix_kernel_properties
        D hgt gamma a hgamma ha Gamma hGamma hNon haR,
      canonical_superquadratic_dirichlet_comparison
        D hn hgt gamma a hgamma ha Gamma hGamma hNon haR,?_⟩
    rw [if_pos hgt]
    exact canonical_superquadratic_source_readout
      D hgt gamma a hgamma ha Gamma hGamma hNon haR
  · have hlt : p < 2 := by
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact hh
      · exact False.elim (hgt hh)
    let G := actualSingularGreenKernel (toSourceDomain D)
      hp hlt gamma a hgamma ha R R.isOpen hRreg haR
    obtain ⟨hKernel,hDirichlet,hSource⟩ :=
      canonical_singular_matrix_source_properties D hn hp hlt gamma a hgamma ha Gamma haR
    refine ⟨R,G,rfl,hKernel,hDirichlet,?_⟩
    rw [if_neg hgt]
    exact hSource

end PalomarPaper
end
