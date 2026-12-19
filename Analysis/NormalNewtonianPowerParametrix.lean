module
public import NormalNewtonianPhysicalResidualBound
public import NormalLogCommonPhysicalRoom
public import NormalLogChartInverseAgreement
import Mathlib.Tactic

/-! One original-coordinate Newtonian parametrix family on ONE physical
ball for BOTH varying observation and pole. The same jointly smooth inverse
realizes every point law, with the actual density-correct rough residual.
The actual uniform residual power cap is constructed before both points.
The original native Green comparison remains a later step.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local notation "E" => X (m+3)

theorem exists_normalNewtonian_common_power_parametrix
    (g : MetricField (m+3)) (hg : SmoothMetric univ g)
    (K Y Ω : Set E) (hK : IsCompact K) (hY : IsOpen Y) (hYK : Y ⊆ K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hcΩ : IsCompact (closure Ω))
    (q0 : E) (hq0 : q0 ∈ Y) :
    ∃ (R : ℝ) (expMap : E × E → E) (t C s M : ℝ)
      (D : Set (E × E)) (Z : E × E → E),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates K Ω g expMap (fun _ => R) ∧
      0 < t ∧ t < R ∧ 0 ≤ C ∧ 0 < s ∧ 0≤M ∧ IsOpen D ∧ ContDiffOn ℝ ∞ Z D ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D) ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ Ω ×ˢ Y) ∧
      (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
        ‖Z p‖ < t / 2 ∧
        normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p) = p.1) ∧
      (∀ q ∈ Y,Z (q,q) = 0) ∧
      (∀ q ∈ K,∀ z ∈ Metric.ball (0 : E) t,z≠0 →
        |normalNewtonianResidual g (fun q => smoothMetricFrame (g q)) expMap q z| ≤ C/‖z‖^((m+3)-2)) ∧
      (∀ p∈Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,p.1≠p.2 →
        |normalNewtonianJointPhysicalResidual g (fun q => smoothMetricFrame (g q)) expMap Z p|≤
          M/dist p.1 p.2^((m+3)-2)) ∧
      ∀ q ∈ Metric.closedBall q0 s,
        LocallyIntegrableOn (fun x => fundamentalSolution (m+3) (Z (x,q)))
          (Metric.ball q0 s) ∧
        LocallyIntegrableOn
          (fun x => normalNewtonianJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
            expMap Z (x,q)) (Metric.ball q0 s) ∧
        ∀ psi : E → ℝ,ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ Metric.ball q0 s →
          Integrable (fun x => fundamentalSolution (m+3) (Z (x,q)) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) ∧
          Integrable (fun x =>
            normalNewtonianJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
              expMap Z (x,q) * psi x) ∧
          (∫ x,fundamentalSolution (m+3) (Z (x,q)) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) =
            psi q + ∫ x,
              normalNewtonianJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
                expMap Z (x,q) * psi x := by
  obtain ⟨R,expMap,t,C,s,D,Z,hR,hExp,hN,ht,htR,hC,hs,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hBound,hModels⟩ :=
    exists_normalNewtonian_common_physical_point_law g hg K Y Ω hK hY hYK
      hΩ hKΩ hcΩ q0 hq0
  have hq0B : q0∈Metric.closedBall q0 s := Metric.mem_closedBall_self hs.le
  have hCentersY : Metric.closedBall q0 s⊆Y := by
    intro q hq
    exact (hPhysical (show (q0,q)∈Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
      from ⟨hq0B,hq⟩)).2
  have hCentersK : Metric.closedBall q0 s⊆K := hCentersY.trans hYK
  obtain ⟨M,hM,hPower⟩ := normalNewtonianJointPhysicalResidual_uniform_power_bound
    g hg K Ω expMap hExp R hN q0 s D Z hD hZ hRoom hCentersK t ht htR
    (fun p hp => lt_trans (hRight p hp).1 (half_lt_self ht))
    (fun p hp => (hRight p hp).2)
    (fun q hq => hDiag q (hCentersY hq)) C hC hBound
  exact ⟨R,expMap,t,C,s,M,D,Z,hR,hExp,hN,ht,htR,hC,hs,hM,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hBound,hPower,hModels⟩

end WeightedCalderon.DistributionRegularity
