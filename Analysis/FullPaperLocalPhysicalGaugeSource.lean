module
public import production_contract_full.LocalPhysicalGaugeStatements
public import FullPaperBoundaryNormalGaugeSourceBridge
public import FullPaperLocalGreenScalingSourceBridge
public import SourcePhysicalGaugeBoundary
public import SourcePhysicalGaugeOverlap
/-! Both pure original physical gauge alternatives, preserving their full
hypotheses. Codex AI. Source rigidity/Cauchy/Piola proofs and
pinned normal calculus are reused with attribution through the imported modules. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ContDiff InnerProductSpace Gradient Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem boundary_gauge_identity : BoundaryGaugeIdentity := by
  intro m hn p hp D U V hU hV γs γt us ut hγs hγt hus hut
    hγspos hγtpos hns hnt heqs heqt F hF hMap hInterior hfix hmetric
    hDir hFlux P hPU hP
  have hm : EqOn
      (WeightedCalderon.ConductivityMetric.linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric
        (WeightedCalderon.ConductivityMetric.linearizedMetric p γt (gradient ut)) F)
      (U∩(D.carrier : Set (Space (m+1)))) := by
    simp only [linearizedMetric_eq_source,pullbackMetric_eq_source] at hmetric
    exact hmetric
  have hf : EqOn
      (WeightedCalderon.ConductivityMetric.originalNonlinearNormalFlux
        (toSourceDomain D) p γs us)
      (WeightedCalderon.ConductivityMetric.originalNonlinearNormalFlux
        (toSourceDomain D) p γt ut)
      (U∩frontier (D.carrier : Set (Space (m+1)))) := by
    simpa only [boundaryNonlinearNormalFlux_eq_source] using hFlux
  exact WeightedCalderon.ConductivityMetric.physical_gauge_identity_boundary_of_source_cauchy_data
    hn p hp (toSourceDomain D) U V hU hV γs γt us ut hγs hγt hus hut
    hγspos hγtpos hns hnt heqs heqt F hF hMap hInterior hfix hm hDir hf P hPU hP

theorem overlap_gauge_identity : OverlapGaugeIdentity := by
  intro n hn p hp Vs Ut γs γt us ut hγs hγt hus hut
    hγspos hγtpos hns hnt heqs heqt F hF hMap hmetric
    O hO hOV hFknown huknown P hPV hPO
  letI : NeZero n := ⟨by omega⟩
  have hm : EqOn
      (WeightedCalderon.ConductivityMetric.linearizedMetric p γs (gradient us))
      (CalderonN.pullbackMetric
        (WeightedCalderon.ConductivityMetric.linearizedMetric p γt (gradient ut)) F)
      (Vs : Set (Space n)) := by
    simp only [linearizedMetric_eq_source,pullbackMetric_eq_source] at hmetric
    exact hmetric
  exact WeightedCalderon.ConductivityMetric.physical_gauge_identity_near_regular_overlap
    hn p hp Vs Ut γs γt us ut hγs hγt hus hut hγspos hγtpos hns hnt
    heqs heqt F hF hMap hm O hO hOV hFknown huknown P hPV hPO

end PalomarPaper
end
