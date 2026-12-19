module
public import PlanarNormalLogPhysicalResidualBound
public import UniformRoughPointSourceLp
import Mathlib.Tactic

/-! A genuine original-coordinate logarithmic parametrix with a UNIFORM rough
L2 residual on ONE fixed physical ball, for every pole in its closed ball.
The same global normal map and jointly smooth inverse supply every point law.
The actual rough-source norm budget precedes ALL poles and tests. No delta
or native Green column is placed in L2. Native Green comparison remains open.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

theorem exists_planar_normalLog_physical_L2_parametrix
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (K Y Ω : Set E) (hK : IsCompact K) (hY : IsOpen Y) (hYK : Y ⊆ K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hcΩ : IsCompact (closure Ω))
    (q0 : E) (hq0 : q0 ∈ Y) :
    ∃ (R : ℝ) (expMap : E × E → E) (t s M N : ℝ)
      (D : Set (E × E)) (Z : E × E → E),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates K Ω g expMap (fun _ => R) ∧
      0 < t ∧ t < R ∧ 0 < s ∧ 0 ≤ M ∧ 0 ≤ N ∧ IsOpen D ∧ ContDiffOn ℝ ∞ Z D ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D) ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ Ω ×ˢ Y) ∧
      (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
        ‖Z p‖ < t / 2 ∧
        normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p) = p.1) ∧
      (∀ q ∈ Y,Z (q,q) = 0) ∧
      (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
        |normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
          expMap Z p| ≤ M) ∧
      ∀ q ∈ Metric.closedBall q0 s,
        LocallyIntegrableOn (fun x => fundamentalSolution 2 (Z (x,q)))
          (Metric.ball q0 s) ∧
        ∃ F : Lp ℝ 2 (volume.restrict (Metric.ball q0 s)),
          (F : E → ℝ) =ᵐ[volume.restrict (Metric.ball q0 s)]
            (fun x => normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
              expMap Z (x,q)) ∧ ‖F‖ ≤ N ∧
          ∀ psi : E → ℝ,ContDiff ℝ ∞ psi → HasCompactSupport psi →
            tsupport psi ⊆ Metric.ball q0 s →
            Integrable (fun x => fundamentalSolution 2 (Z (x,q)) *
              scalarMatrixNegativeDivergence
                (fun i j y => divergenceCoeff g y i j) psi x) ∧
            Integrable (fun x => F x * psi x) (volume.restrict (Metric.ball q0 s)) ∧
            (∫ x,fundamentalSolution 2 (Z (x,q)) *
              scalarMatrixNegativeDivergence
                (fun i j y => divergenceCoeff g y i j) psi x) =
              psi q + ∫ x,F x * psi x ∂volume.restrict (Metric.ball q0 s) := by
  obtain ⟨R,expMap,t,C,s,D,Z,hR,hExp,hNK,ht,htR,hC,hs,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hBound,hPoint⟩ :=
    exists_planar_normalLog_common_physical_point_law
      g hg K Y Ω hK hY hYK hΩ hKΩ hcΩ q0 hq0
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  have hq0s : q0 ∈ Metric.closedBall q0 s := Metric.mem_closedBall_self hs.le
  have hCenters : Metric.closedBall q0 s ⊆ K := by
    intro q hq
    have hp : (q0,q) ∈ Ω ×ˢ Y :=
      hPhysical (show (q0,q) ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s from ⟨hq0s,hq⟩)
    exact hYK hp.2
  obtain ⟨M,hM,hMbound⟩ := normalLogJointPhysicalResidual_uniform_bound
    g hg K Ω expMap hExp R hNK q0 s D Z hZ hRoom hCenters t htR
      (fun p hp => lt_trans (hRight p hp).1 (half_lt_self ht)) C hC hBound
  let V : Set E := Metric.ball q0 s
  have hV : IsOpen V := Metric.isOpen_ball
  letI : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt
      (measure_mono (Metric.ball_subset_closedBall : V ⊆ Metric.closedBall q0 s))
      (isCompact_closedBall q0 s).measure_lt_top⟩
  obtain ⟨N,hN,hSources⟩ := exists_uniform_rough_L2_point_sources
    V (Metric.closedBall q0 s) hV
    (fun i j y => divergenceCoeff g y i j)
    (fun q x => fundamentalSolution 2 (Z (x,q)))
    (fun q x => normalLogJointPhysicalResidual g e expMap Z (x,q))
    (fun q hq => (hPoint q hq).2.1) M hM
    (fun q hq x hx => hMbound (x,q) ⟨Metric.ball_subset_closedBall hx,hq⟩)
    (fun q hq phi hphi hc hphiV =>
      let h := (hPoint q hq).2.2 phi hphi hc hphiV
      ⟨h.1,h.2.2⟩)
  refine ⟨R,expMap,t,s,M,N,D,Z,hR,hExp,hNK,ht,htR,hs,hM,hN,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hMbound,?_⟩
  intro q hq
  exact ⟨(hPoint q hq).1,hSources q hq⟩

end WeightedCalderon.DistributionRegularity
