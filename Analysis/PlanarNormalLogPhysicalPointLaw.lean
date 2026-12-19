module
public import PlanarNormalLogMetricPointLaw
public import ChartPoissonPointTransport
public import MetricPointMatrixTransport
import Mathlib.Tactic

/-! Original-coordinate point laws for the ACTUAL normal logarithm charts.
The chart, point-source identity, densities and rough source are constructed
from the genuine metric. The point mass is separate from the rough forcing.
This is not yet the original native Green comparison or a uniform L2 norm bound.
New assembly: Codex AI; reviewed normal/metric transports reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

def normalLogResidual (g : MetricField 2) (e : Frame 2)
    (expMap : E × E → E) (q z : E) : ℝ :=
  planarCoefficientResidual
    (fun i j w => normalLogCoefficientFamily g e expMap (q,w) i j -
      (if i = j then 1 else 0)) z

def normalLogMetricResidual (g : MetricField 2) (e : Frame 2)
    (expMap : E × E → E) (q z : E) : ℝ :=
  normalLogResidual g e expMap q z /
    chartVolume (fun w => normalLogMetricFamily g e expMap (q,w)) z

def normalLogPhysicalResidual (g : MetricField 2) (e : Frame 2)
    (expMap : E × E → E) (q : E) (c : OpenPartialHomeomorph E E) (x : E) : ℝ :=
  chartVolume g x * normalLogMetricResidual g e expMap q (c.symm x)

theorem exists_planar_normalLog_physical_point_law
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (K Ω : Set E) (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : E × E → E) (t C : ℝ),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates K Ω g expMap (fun _ => R) ∧
      0 < t ∧ t < R ∧ 0 ≤ C ∧
      (∀ q ∈ K,∀ z ∈ Metric.ball (0 : E) t,
        |normalLogResidual g (fun q => smoothMetricFrame (g q)) expMap q z| ≤ C) ∧
      ∀ q ∈ K,∃ c : OpenPartialHomeomorph E E,
        c.source = Metric.ball (0 : E) t ∧
        (c : E → E) = normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap q ∧
        ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
        c 0 = q ∧ c.target ⊆ Ω ∧
        LocallyIntegrableOn (fun x => fundamentalSolution 2 (c.symm x)) c.target ∧
        LocallyIntegrableOn
          (normalLogPhysicalResidual g (fun q => smoothMetricFrame (g q)) expMap q c)
          c.target ∧
        ∀ psi : E → ℝ,ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ c.target →
          Integrable (fun x => fundamentalSolution 2 (c.symm x) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) ∧
          Integrable (fun x =>
            normalLogPhysicalResidual g (fun q => smoothMetricFrame (g q))
              expMap q c x * psi x) ∧
          (∫ x,fundamentalSolution 2 (c.symm x) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) =
            psi q + ∫ x,
              normalLogPhysicalResidual g (fun q => smoothMetricFrame (g q))
                expMap q c x * psi x := by
  obtain ⟨R,expMap,t,C,hR,hExp,hN,ht,htR,hC,hModel⟩ :=
    exists_planar_normalLog_metric_point_law g hg K Ω hK hΩ hKΩ hcΩ
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  refine ⟨R,expMap,t,C,hR,hExp,hN,ht,htR,hC,?_,?_⟩
  · intro q hq z hz
    exact (hModel q hq).2.1 z hz
  · intro q hq
    obtain ⟨hgN,hBound,hRLI,hQLI,hNormalLaw⟩ := hModel q hq
    let gN : MetricField 2 := fun z => normalLogMetricFamily g e expMap (q,z)
    obtain ⟨c,hcs,hct,hcF,hc,hci,hc0,hcΩ⟩ :=
      exists_normalLog_smooth_chart hExp
        (normalCoordinates_mono_radius ht htR.le hN) e hq
        (normalLogCanonicalFrame_orthonormal g hg q)
    have hG : gN = pullbackMetric g c := by
      rw [hcF]
      funext z
      exact normalLogMetricFamily_eq_pullbackMetric g e expMap hExp q z
    have hgT : SmoothMetric c.target g :=
      ⟨fun i j => (hg.1 i j).mono (subset_univ _),
        fun x _ => hg.2 x (mem_univ x)⟩
    have hfN : LocallyIntegrableOn (fundamentalSolution 2) c.source :=
      (locallyIntegrable_fundamentalSolution 2).locallyIntegrableOn c.source
    have hQsource : LocallyIntegrableOn (normalLogMetricResidual g e expMap q) c.source := by
      rw [hcs]
      exact hQLI
    have hLaw (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
        (hcphi : HasCompactSupport phi) (hsphi : tsupport phi ⊆ c.source) :
        (∫ z,fundamentalSolution 2 z * (-laplace (pullbackMetric g c) phi z)
          ∂chartVolumeMeasure c.source (pullbackMetric g c)) =
        phi 0 + ∫ z,normalLogMetricResidual g e expMap q z * phi z
          ∂chartVolumeMeasure c.source (pullbackMetric g c) := by
      rw [← hG,hcs]
      exact (hNormalLaw phi hphi hcphi (hcs ▸ hsphi)).2.2
    obtain ⟨hfT,hMetricLaw⟩ := metric_point_law_transport_through_chart
      c hc hci g hgT 0 (by rw [hcs]; exact Metric.mem_ball_self ht)
      (fundamentalSolution 2) (normalLogMetricResidual g e expMap q)
      hfN hQsource hLaw
    have hgSource : SmoothMetric c.source gN := by rw [hcs]; exact hgN
    have hQT : LocallyIntegrableOn
        ((normalLogMetricResidual g e expMap q) ∘ c.symm) c.target :=
      WeightedCalderon.GreenSource.locallyIntegrableOn_comp_smooth_chart_inverse
        c hc hci hgSource hQsource
    have hTargetLaw (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)
        (hcpsi : HasCompactSupport psi) (hspsi : tsupport psi ⊆ c.target) :
        (∫ x,fundamentalSolution 2 (c.symm x) * (-laplace g psi x)
          ∂chartVolumeMeasure c.target g) =
        psi q + ∫ x,normalLogMetricResidual g e expMap q (c.symm x) * psi x
          ∂chartVolumeMeasure c.target g := by
      simpa only [hc0] using (hMetricLaw psi hpsi hcpsi hspsi).2.2
    obtain ⟨hPhysicalSource,hMatrixLaw⟩ := metric_point_law_to_matrix
      c.target c.open_target g hgT q (fun x => fundamentalSolution 2 (c.symm x))
      (fun x => normalLogMetricResidual g e expMap q (c.symm x)) hfT hQT hTargetLaw
    exact ⟨c,hcs,hcF,hc,hci,hc0,hcΩ,hfT,hPhysicalSource,hMatrixLaw⟩

end WeightedCalderon.DistributionRegularity
