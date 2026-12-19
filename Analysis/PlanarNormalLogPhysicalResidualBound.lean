module
public import PlanarNormalLogCommonPointLaw
import Mathlib.Tactic

/-! A uniform bound for the ACTUAL original-coordinate rough residual on the
whole common closed product, including its diagonal. Smooth positive density
ratios are bounded on the actual compact product; the normal residual cap is
the earlier constructed bound. No desired physical bound is assumed.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

theorem normalLogJointPhysicalResidual_uniform_bound
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (K Ω : Set E)
    (expMap : E × E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hNormal : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s : ℝ) (D : Set (E × E)) (Z : E × E → E)
    (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D)
    (hCenters : Metric.closedBall q0 s ⊆ K)
    (t : ℝ) (htR : t < R)
    (hZn : ∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,‖Z p‖ < t)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ q ∈ K,∀ z ∈ Metric.ball (0 : E) t,
      |normalLogResidual g (fun q => smoothMetricFrame (g q)) expMap q z| ≤ C) :
    ∃ M ≥ 0,∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
      |normalLogJointPhysicalResidual g (fun q => smoothMetricFrame (g q)) expMap Z p| ≤ M := by
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  let B := Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
  have hB : IsCompact B := (isCompact_closedBall q0 s).prod (isCompact_closedBall q0 s)
  have hgEntries (i j : Fin 2) : ContDiff ℝ ∞ (fun x => g x i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  have he := normalLogCanonicalFrame_smooth g hg
  have hM (i j : Fin 2) : ContDiffOn ℝ ∞
      (fun p : E × E => normalLogMetricFamily g e expMap (p.2,Z p) i j) D :=
    (contDiff_normalLogMetricFamily_entries g hgEntries e he expMap hExp i j).contDiffOn.comp
      (contDiff_snd.contDiffOn.prodMk hZ) (fun _ _ => mem_univ _)
  let sigma : E × E → ℝ := fun p =>
    Real.sqrt (normalLogMetricFamily g e expMap (p.2,Z p)).det
  have hSigma : ContinuousOn sigma B :=
    ((contDiffOn_det_of_entries hM).continuousOn.sqrt).mono hRoom
  have hSigmaPos (p : E × E) (hp : p ∈ B) : 0 < sigma p := by
    have hgΩ : SmoothMetric Ω g :=
      ⟨fun i j => (hg.1 i j).mono (subset_univ _),
        fun x _ => hg.2 x (mem_univ x)⟩
    have hGN := smoothMetric_normalLogMetricFamily_on_ball hgΩ hExp hNormal e
      (hCenters hp.2) (normalLogCanonicalFrame_orthonormal g hg p.2)
    have hzR : Z p ∈ Metric.ball (0 : E) R :=
      mem_ball_zero_iff.mpr (lt_trans (hZn p hp) htR)
    exact Real.sqrt_pos.mpr (hGN.2 (Z p) hzR).det_pos
  have hRho : ContinuousOn (fun p : E × E => chartVolume g p.1) B :=
    (continuousOn_metricVolumeDensity hg).comp continuous_fst.continuousOn
      (fun _ _ => mem_univ _)
  have hRatio : ContinuousOn (fun p : E × E => chartVolume g p.1 / sigma p) B := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using!
      hRho.mul (hSigma.inv₀ (fun p hp => (hSigmaPos p hp).ne'))
  obtain ⟨A,hA⟩ := hB.exists_bound_of_continuousOn
    (f := fun p : E × E => chartVolume g p.1 / sigma p) hRatio
  refine ⟨max A 0 * C,mul_nonneg (le_max_right _ _) hC,?_⟩
  intro p hp
  have hRes := hBound p.2 (hCenters hp.2) (Z p)
    (mem_ball_zero_iff.mpr (hZn p hp))
  have hFactor : |chartVolume g p.1 / sigma p| ≤ max A 0 :=
    by
      have hb : |chartVolume g p.1 / sigma p| ≤ A := by
        simpa only [Real.norm_eq_abs] using hA p hp
      exact hb.trans (le_max_left _ _)
  have hEq : normalLogJointPhysicalResidual g e expMap Z p =
      (chartVolume g p.1 / sigma p) * normalLogResidual g e expMap p.2 (Z p) := by
    change chartVolume g p.1 *
      (normalLogResidual g e expMap p.2 (Z p) / sigma p) =
        (chartVolume g p.1 / sigma p) * normalLogResidual g e expMap p.2 (Z p)
    ring
  rw [hEq,abs_mul]
  exact mul_le_mul hFactor hRes (abs_nonneg _) (le_max_right _ _)

end WeightedCalderon.DistributionRegularity
