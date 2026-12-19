module
public import production_contract_full.LocalGreenGaugeStatements
public import FullPaperLocalGreenScalingSourceBridge
/-! Source proofs of the four pure local Green/metric statements.
The entire original native-distribution hypotheses and conclusions are retained.
Codex AI; attribution to the imported checked native jet,
continuation and paired-coordinate proofs and pinned BSD-3 calculus. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem local_green_second_jets : LocalGreenSecondJets := by
  intro m hn S g hg T G hData hConn cOuter cInner R r hR hr hInner hOuter
    P hP U hU hUne hUInner hSep
  have hT := metricGreenData_first_law_source (Nat.succ_pos m) S g hg G T hData
  have hSym := metricGreenData_symmetry_source S g G T hData
  have hG := hData.2.2.1
  have hToff := hData.2.2.2
  have hPS : P∈(S : Set (Space (m+1))) :=
    hOuter (subset_closure (hInner (subset_closure hP)))
  have hUS : U⊆(S : Set (Space (m+1))) := fun x hx =>
    hOuter (subset_closure (hInner (subset_closure (hUInner hx))))
  have hPU : P∉U := fun hp => hSep (subset_closure hp)
  dsimp only
  rw [greenPoleSecondJet_eq_source S G hG hUS P hPS hPU,
    secondJetLaplace_eq_source]
  exact native_local_green_second_jets hn S g hg T hT hSym G hG hToff hConn
    cOuter cInner R r hR hr hInner hOuter P hP hU hUne hUInner hSep

theorem local_metric_continuation : LocalMetricContinuation := by
  intro m hn S g₁ hg₁ T₁ G₁ hData₁ g₂ hg₂ T₂ G₂ hData₂
    W hW hWS N hN h0N hNS Q hQ h0Q q hq hq0 hDq0 hKnown
    hCoord₁ hCoord₂ hMetric hGreen
  have hT₁ := metricGreenData_first_law_source (Nat.succ_pos m) S g₁ hg₁ G₁ T₁ hData₁
  have hT₂ := metricGreenData_first_law_source (Nat.succ_pos m) S g₂ hg₂ G₂ T₂ hData₂
  exact native_local_metric_continuation hn
    S g₁ hg₁ T₁ hT₁ (metricGreenData_symmetry_source S g₁ G₁ T₁ hData₁)
      G₁ hData₁.2.2.1 hData₁.2.2.2
    g₂ hg₂ T₂ hT₂ (metricGreenData_symmetry_source S g₂ G₂ T₂ hData₂)
      G₂ hData₂.2.2.1 hData₂.2.2.2 hW hWS
    hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown hCoord₁ hCoord₂ hMetric hGreen

theorem paired_green_hessians : PairedGreenHessians := by
  intro m hn S g₁ hg₁ T₁ G₁ hData₁ g₂ hg₂ T₂ G₂ hData₂
    W hW hWS N hN h0N hNS Q hQ h0Q q hq hq0 hDq0 hKnown
    hCoord₁ hCoord₂ hMetric hGreen
  have hT₁ := metricGreenData_first_law_source (Nat.succ_pos m) S g₁ hg₁ G₁ T₁ hData₁
  have hT₂ := metricGreenData_first_law_source (Nat.succ_pos m) S g₂ hg₂ G₂ T₂ hData₂
  exact native_paired_green_hessian_corollary hn
    S g₁ hg₁ T₁ hT₁ (metricGreenData_symmetry_source S g₁ G₁ T₁ hData₁)
      G₁ hData₁.2.2.1 hData₁.2.2.2
    g₂ hg₂ T₂ hT₂ (metricGreenData_symmetry_source S g₂ G₂ T₂ hData₂)
      G₂ hData₂.2.2.1 hData₂.2.2.2 hW hWS
    hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown hCoord₁ hCoord₂ hMetric hGreen

theorem paired_green_coordinates : PairedGreenCoordinates := by
  intro m hn S g₁ hg₁ T₁ G₁ hData₁ g₂ hg₂ T₂ G₂ hData₂
    W hW hWS N hN h0N hNS Q hQ h0Q q hq hq0 hDq0 hKnown hMetric hGreen
  have hT₁ := metricGreenData_first_law_source (Nat.succ_pos m) S g₁ hg₁ G₁ T₁ hData₁
  have hT₂ := metricGreenData_first_law_source (Nat.succ_pos m) S g₂ hg₂ G₂ T₂ hData₂
  simp only [pullbackMetric_eq_source]
  exact native_paired_green_harmonic_coordinates_corollary hn
      S g₁ hg₁ T₁ hT₁ (metricGreenData_symmetry_source S g₁ G₁ T₁ hData₁)
        G₁ hData₁.2.2.1 hData₁.2.2.2
      g₂ hg₂ T₂ hT₂ (metricGreenData_symmetry_source S g₂ G₂ T₂ hData₂)
        G₂ hData₂.2.2.1 hData₂.2.2.2 hW hWS
      hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown hMetric hGreen

end PalomarPaper
end
