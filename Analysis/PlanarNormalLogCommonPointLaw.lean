module
public import PlanarNormalLogPhysicalPointLaw
public import NormalLogCommonPhysicalRoom
public import NormalLogChartInverseAgreement
import Mathlib.Tactic

/-! One original-coordinate logarithmic parametrix family on ONE physical
ball for BOTH varying observation and pole. The same jointly smooth inverse
realizes every point law, with the actual density-correct rough residual.
The native Green comparison and uniform source norm remain later steps.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

def normalLogJointPhysicalResidual (g : MetricField 2) (e : Frame 2)
    (expMap Z : E × E → E) (p : E × E) : ℝ :=
  chartVolume g p.1 * normalLogMetricResidual g e expMap p.2 (Z p)

theorem exists_planar_normalLog_common_physical_point_law
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (K Y Ω : Set E) (hK : IsCompact K) (hY : IsOpen Y) (hYK : Y ⊆ K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hcΩ : IsCompact (closure Ω))
    (q0 : E) (hq0 : q0 ∈ Y) :
    ∃ (R : ℝ) (expMap : E × E → E) (t C s : ℝ)
      (D : Set (E × E)) (Z : E × E → E),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates K Ω g expMap (fun _ => R) ∧
      0 < t ∧ t < R ∧ 0 ≤ C ∧ 0 < s ∧ IsOpen D ∧ ContDiffOn ℝ ∞ Z D ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D) ∧
      (Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ Ω ×ˢ Y) ∧
      (∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
        ‖Z p‖ < t / 2 ∧
        normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p) = p.1) ∧
      (∀ q ∈ Y,Z (q,q) = 0) ∧
      (∀ q ∈ K,∀ z ∈ Metric.ball (0 : E) t,
        |normalLogResidual g (fun q => smoothMetricFrame (g q)) expMap q z| ≤ C) ∧
      ∀ q ∈ Metric.closedBall q0 s,
        LocallyIntegrableOn (fun x => fundamentalSolution 2 (Z (x,q)))
          (Metric.ball q0 s) ∧
        LocallyIntegrableOn
          (fun x => normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
            expMap Z (x,q)) (Metric.ball q0 s) ∧
        ∀ psi : E → ℝ,ContDiff ℝ ∞ psi → HasCompactSupport psi →
          tsupport psi ⊆ Metric.ball q0 s →
          Integrable (fun x => fundamentalSolution 2 (Z (x,q)) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) ∧
          Integrable (fun x =>
            normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
              expMap Z (x,q) * psi x) ∧
          (∫ x,fundamentalSolution 2 (Z (x,q)) *
            scalarMatrixNegativeDivergence
              (fun i j y => divergenceCoeff g y i j) psi x) =
            psi q + ∫ x,
              normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q))
                expMap Z (x,q) * psi x := by
  obtain ⟨R,expMap,t,C,hR,hExp,hNK,ht,htR,hC,hBound,hModel⟩ :=
    exists_planar_normalLog_physical_point_law g hg K Ω hK hΩ hKΩ hcΩ
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  have hNY : NormalCoordinates Y Ω g expMap (fun _ => R) :=
    normalCoordinates_mono_centers (Y := Y) (K := K) (g := g) hNK hYK
  obtain ⟨s,hs,D,hD,Z,hZ,hRoom,hPhysical,hRight,hDiag,hZero⟩ :=
    exists_normalLog_common_physical_room hY g hg e
      (normalLogCanonicalFrame_smooth g hg)
      (fun q _ => normalLogCanonicalFrame_orthonormal g hg q) hR hNY
      q0 hq0 (t/2) (half_pos ht)
  refine ⟨R,expMap,t,C,s,D,Z,hR,hExp,hNK,ht,htR,hC,hs,hD,hZ,hRoom,hPhysical,
    fun p hp => ⟨(hRight p hp).1,(hRight p hp).2.2⟩,hDiag,hBound,?_⟩
  intro q hq
  have hq0s : q0 ∈ Metric.closedBall q0 s := Metric.mem_closedBall_self hs.le
  have hqY : q ∈ Y := by
    have hh : (q0,q) ∈ Ω ×ˢ Y :=
      hPhysical (show (q0,q) ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s from ⟨hq0s,hq⟩)
    exact hh.2
  obtain ⟨c,hcs,hcF,hc,hci,hc0,hcΩ,hPhi,hSource,hLaw⟩ := hModel q (hYK hqY)
  have hInv := normalLogChart_inverse_eqOn_of_forward e expMap q t c hcs hcF
    (Metric.closedBall q0 s) (fun x => Z (x,q))
    (fun x hx => lt_trans (hRight (x,q) ⟨hx,hq⟩).1 (half_lt_self ht))
    (fun x hx => (hRight (x,q) ⟨hx,hq⟩).2.2)
  let V : Set E := Metric.ball q0 s
  have hV : IsOpen V := Metric.isOpen_ball
  have hVB : V ⊆ Metric.closedBall q0 s := Metric.ball_subset_closedBall
  have hVT : V ⊆ c.target := hVB.trans hInv.1
  have hPhiAE : (fun x => fundamentalSolution 2 (c.symm x)) =ᵐ[volume.restrict V]
      (fun x => fundamentalSolution 2 (Z (x,q))) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [hInv.2 (hVB hx)]
  have hSourceAE : normalLogPhysicalResidual g e expMap q c =ᵐ[volume.restrict V]
      (fun x => normalLogJointPhysicalResidual g e expMap Z (x,q)) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    simp only [normalLogPhysicalResidual,normalLogJointPhysicalResidual,hInv.2 (hVB hx)]
  refine ⟨(locallyIntegrableOn_congr hPhiAE).mp (hPhi.mono_set hVT),
    (locallyIntegrableOn_congr hSourceAE).mp (hSource.mono_set hVT),?_⟩
  intro psi hpsi hcpsi hspsi
  have hData := hLaw psi hpsi hcpsi (hspsi.trans hVT)
  have hLhs : (fun x => fundamentalSolution 2 (c.symm x) *
      scalarMatrixNegativeDivergence (fun i j y => divergenceCoeff g y i j) psi x) =
      (fun x => fundamentalSolution 2 (Z (x,q)) *
        scalarMatrixNegativeDivergence (fun i j y => divergenceCoeff g y i j) psi x) := by
    funext x
    by_cases hx : x ∈ V
    · rw [hInv.2 (hVB hx)]
    · rw [scalarMatrixNegativeDivergence_zero_off_tsupport _ psi x
        (fun h => hx (hspsi h)),mul_zero,mul_zero]
  have hRhs : (fun x => normalLogPhysicalResidual g e expMap q c x * psi x) =
      (fun x => normalLogJointPhysicalResidual g e expMap Z (x,q) * psi x) := by
    funext x
    by_cases hx : x ∈ V
    · simp only [normalLogPhysicalResidual,normalLogJointPhysicalResidual,hInv.2 (hVB hx)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hspsi h)),mul_zero,mul_zero]
  rw [hLhs,hRhs] at hData
  exact hData

end WeightedCalderon.DistributionRegularity
