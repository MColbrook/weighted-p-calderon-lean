module
public import PlanarNormalLogPointIdentity
public import PlanarLogResidualLp
public import NormalLogChartMetric
public import NormalLogSmallRadius
public import MatrixPointMetricDensity
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.LocalIntegrability
import Mathlib.Tactic

/-! The ACTUAL constructed logarithmic model satisfies its metric-volume
point law on one normal ball shared by every compact pole center. The smaller
ball lies inside both the protected chart and the residual room. Its rough
forcing and local integrability are derived, with rho in the denominator.
New assembly: Codex AI; no point-law or source witness is an input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => X 2

theorem exists_planar_normalLog_metric_point_law
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (Y Ω : Set E) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y ⊆ Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : E × E → E) (t C : ℝ),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧
      0 < t ∧ t < R ∧ 0 ≤ C ∧
      ∀ q ∈ Y,
        let gN : MetricField 2 := fun z =>
          normalLogMetricFamily g (fun q => smoothMetricFrame (g q)) expMap (q,z)
        let b : Fin 2 → Fin 2 → E → ℝ := fun i j z =>
          divergenceCoeff gN z i j - (if i = j then 1 else 0)
        SmoothMetric (Metric.ball (0 : E) t) gN ∧
        (∀ z ∈ Metric.ball (0 : E) t, |planarCoefficientResidual b z| ≤ C) ∧
        LocallyIntegrableOn (planarCoefficientResidual b) (Metric.ball (0 : E) t) ∧
        LocallyIntegrableOn
          (fun z => planarCoefficientResidual b z / chartVolume gN z)
          (Metric.ball (0 : E) t) ∧
        ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
          tsupport phi ⊆ Metric.ball (0 : E) t →
          Integrable (fun z => fundamentalSolution 2 z * (-laplace gN phi z))
            (chartVolumeMeasure (Metric.ball (0 : E) t) gN) ∧
          Integrable (fun z => planarCoefficientResidual b z /
            chartVolume gN z * phi z)
            (chartVolumeMeasure (Metric.ball (0 : E) t) gN) ∧
          (∫ z,fundamentalSolution 2 z * (-laplace gN phi z)
            ∂chartVolumeMeasure (Metric.ball (0 : E) t) gN) =
            phi 0 + ∫ z,planarCoefficientResidual b z /
              chartVolume gN z * phi z
              ∂chartVolumeMeasure (Metric.ball (0 : E) t) gN := by
  obtain ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,hBound,hPoint⟩ :=
    exists_planar_normalLog_constructed_point_identity g hg Y Ω hY hΩ hYΩ hcΩ
  let t := min (R/2) (r/2)
  have ht : 0 < t := lt_min (half_pos hR) (half_pos hr)
  have htR : t < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have htr : t ≤ r := (min_le_right _ _).trans (half_le_self hr.le)
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  have hgΩ : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ Ω),
      fun q _ => hg.2 q (mem_univ q)⟩
  refine ⟨R,expMap,t,C,hR,hExp,hN,ht,htR,hC,?_⟩
  intro q hq
  let U : Set E := Metric.ball (0 : E) t
  let gN : MetricField 2 := fun z => normalLogMetricFamily g e expMap (q,z)
  let b : Fin 2 → Fin 2 → E → ℝ := fun i j z =>
    divergenceCoeff gN z i j - (if i = j then 1 else 0)
  have hU : IsOpen U := Metric.isOpen_ball
  have hUR : U ⊆ Metric.ball (0 : E) R := Metric.ball_subset_ball htR.le
  have hUr : U ⊆ Metric.closedBall (0 : E) r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall htr)
  have hgNR := smoothMetric_normalLogMetricFamily_on_ball hgΩ hExp hN e hq
    (normalLogCanonicalFrame_orthonormal g hg q)
  have hgN : SmoothMetric U gN :=
    ⟨fun i j => (hgNR.1 i j).mono hUR,fun z hz => hgNR.2 z (hUR hz)⟩
  have hb (i j : Fin 2) : ContDiffOn ℝ ∞ (b i j) U :=
    (contDiffOn_divergenceCoeff hgN i j).sub contDiffOn_const
  have hBC (z : E) (hz : z ∈ U) : |planarCoefficientResidual b z| ≤ C :=
    hBound q hq z (hUr hz)
  letI : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt
      (measure_mono (Metric.ball_subset_closedBall : U ⊆ Metric.closedBall 0 t))
      (isCompact_closedBall (0 : E) t).measure_lt_top⟩
  obtain ⟨F,hF,hFN⟩ := exists_planarCoefficientResidual_L2
    U hU b hb U hU.measurableSet Subset.rfl C hC hBC
  have hRf : IntegrableOn (planarCoefficientResidual b) U :=
    ((Lp.memLp F).integrable (by norm_num)).congr hF
  have hRfLI := hRf.locallyIntegrableOn
  have hPhi : LocallyIntegrableOn (fundamentalSolution 2) U :=
    (locallyIntegrable_fundamentalSolution 2).locallyIntegrableOn U
  have hMatrixPoint (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
      (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ U) :
      (∫ z,fundamentalSolution 2 z * scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff gN y i j) phi z) =
      phi 0 + ∫ z,planarCoefficientResidual b z * phi z :=
    hPoint q hq phi hphi hc (hs.trans hUr)
  obtain ⟨hSource,hMetricPoint⟩ := matrix_point_law_to_metric_volume
    U hU gN hgN 0 (fundamentalSolution 2) (planarCoefficientResidual b)
    hPhi hRfLI hMatrixPoint
  exact ⟨hgN,hBC,hRfLI,hSource,hMetricPoint⟩

end WeightedCalderon.DistributionRegularity
