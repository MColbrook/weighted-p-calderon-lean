module
public import production_contract_full.LocalGreenSingularityStatements
public import FullPaperLocalGreenScalingSourceBridge
/-! Pure full singularity/dilation theorem from the checked native Green laws.
Codex AI; exact constants, LF normalization and joint
derivative bounds are reused with attribution to the imported source proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric Filter
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem local_green_singularity_and_dilation : LocalGreenSingularityAndDilation := by
  intro m hn S g hg T G hData h0 B hBc hBSclos TB GB hDataB V hVc hVBclos
  have hT := metricGreenData_first_law_source (Nat.succ_pos m) S g hg G T hData
  have hSym := metricGreenData_symmetry_source S g G T hData
  let hgB := nativeSubdomain_smoothMetric S B (subset_closure.trans hBSclos) g hg
  have hTB := metricGreenData_first_law_source (Nat.succ_pos m) B g hgB GB TB hDataB
  have hSymB := metricGreenData_symmetry_source B g GB TB hDataB
  have hOriginal :=
    nativeMetricGreen_local_singularity_and_dilation
      hn S g hg T hT hSym G hData.2.2.1 hData.2.2.2 h0
      B hBc hBSclos TB hTB hSymB GB hDataB.2.2.1 hDataB.2.2.2 V hVc hVBclos
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [metricDensity_eq_source]
    exact hOriginal.1
  · simpa only [metricPair_eq_source,unitSphereArea_eq_source] using hOriginal.2.1
  · intro lam hlam
    have hgd : SmoothPositiveMatrix
        (dilatedDomain S lam : Set (Space (m+1))) (dilatedMetric g lam) :=
      CalderonN.smoothMetric_dilated hg lam
    simp only [dilatedDomain_eq_source,dilatedMetric_eq_source,dilatedKernel_eq_source,
      dilatedProductDistribution_eq_source S T lam hlam.ne',
      productTestSwap_eq_source,metricDensity_eq_source]
    simp only [firstMetricNegativeTest_eq_source (Nat.succ_pos m)
        (nativeDilatedDomain S lam) (CalderonN.dilatedMetric g lam) hgd,
      secondMetricNegativeTest_eq_source (Nat.succ_pos m)
        (nativeDilatedDomain S lam) (CalderonN.dilatedMetric g lam) hgd]
    exact hOriginal.2.2.1 lam hlam
  · intro h3 D hD delta hdelta hSep j
    simp only [dilatedDomain_eq_source,dilatedKernel_eq_source]
    exact nativeMetricGreen_uniform_dilation_with_smooth_domain
        h3 S g hg T hT hSym G hData.2.2.1 hData.2.2.2 h0 D hD delta hdelta hSep j
  · intro a ha
    simpa only [metricPair_eq_source,unitSphereArea_eq_source] using
      (nativeMetricGreen_local_singularity_all_orders_at_center
        hn S g hg T hT hSym G hData.2.2.1 hData.2.2.2 a ha)

end PalomarPaper
end
