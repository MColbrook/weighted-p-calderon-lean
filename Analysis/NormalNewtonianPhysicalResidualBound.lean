module
public import NormalNewtonianCommonPointLaw
public import NormalLogDistanceComparison
import Mathlib.Tactic

/-! A uniform bound for the ACTUAL original-coordinate rough residual on the
whole common closed product off its diagonal. Smooth positive density
ratios are bounded on the actual compact product; the normal residual power cap is
the earlier constructed bound. Actual normal-map norm comparability is constructed before both points. No desired physical bound is assumed.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local notation "E" => X (m+3)

theorem normalNewtonianJointPhysicalResidual_uniform_power_bound
    (g : MetricField (m+3)) (hg : SmoothMetric univ g)
    (K Ω : Set E)
    (expMap : E × E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hNormal : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s : ℝ) (D : Set (E × E)) (Z : E × E → E) (hD : IsOpen D)
    (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s ⊆ D)
    (hCenters : Metric.closedBall q0 s ⊆ K)
    (t : ℝ) (ht : 0<t) (htR : t < R)
    (hZn : ∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,‖Z p‖ < t)
    (hForward : ∀ p∈Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,
      normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p)=p.1)
    (hDiag : ∀ q∈Metric.closedBall q0 s,Z (q,q)=0)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ q ∈ K,∀ z ∈ Metric.ball (0 : E) t,z≠0 →
      |normalNewtonianResidual g (fun q => smoothMetricFrame (g q)) expMap q z| ≤ C/‖z‖^((m+3)-2)) :
    ∃ M ≥ 0,∀ p ∈ Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s,p.1≠p.2 →
      |normalNewtonianJointPhysicalResidual g (fun q => smoothMetricFrame (g q)) expMap Z p| ≤ M/dist p.1 p.2^((m+3)-2) := by
  let e : Frame (m+3) := fun q => smoothMetricFrame (g q)
  let B := Metric.closedBall q0 s ×ˢ Metric.closedBall q0 s
  have hB : IsCompact B := (isCompact_closedBall q0 s).prod (isCompact_closedBall q0 s)
  have hgEntries (i j : Fin (m+3)) : ContDiff ℝ ∞ (fun x => g x i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  have he := normalLogCanonicalFrame_smooth g hg
  have hM (i j : Fin (m+3)) : ContDiffOn ℝ ∞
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
    (f := fun p : E×E => chartVolume g p.1/sigma p) hRatio
  have hNC : NormalCoordinates (closedBall q0 s) Ω g expMap (fun _ => R) :=
    normalCoordinates_mono_centers hNormal hCenters
  obtain ⟨A0,hA0,B0,hB0,hDistance⟩ := normalLog_inverse_distance_comparison
    e he expMap hExp hNC q0 s t ht.le D hD Z hZ hRoom (Subset.refl _)
    (fun p hp => (hZn p hp).le) hForward hDiag
  let M : ℝ := (max A 0*C)*B0^((m+3)-2)
  have hM : 0≤M := by dsimp only [M]; positivity
  refine ⟨M,hM,?_⟩
  intro p hp hne
  have hz0 : Z p≠0 := by
    intro hz
    have hh := hForward p hp
    rw [hz,normalLogChartMap_zero_of_normalCoordinates hNormal e (hCenters hp.2)] at hh
    exact hne hh.symm
  have hRes := hBound p.2 (hCenters hp.2) (Z p)
    (mem_ball_zero_iff.mpr (hZn p hp)) hz0
  have hFactor : |chartVolume g p.1/sigma p|≤ max A 0 := by
    have hh : |chartVolume g p.1/sigma p|≤A := by
      simpa only [Real.norm_eq_abs] using hA p hp
    exact hh.trans (le_max_left _ _)
  have hEq : normalNewtonianJointPhysicalResidual g e expMap Z p=
      (chartVolume g p.1/sigma p)*normalNewtonianResidual g e expMap p.2 (Z p) := by
    change chartVolume g p.1*
      (normalNewtonianResidual g e expMap p.2 (Z p)/sigma p)=_
    ring
  have hNorm : 0<‖Z p‖ := norm_pos_iff.mpr hz0
  have hDist : 0<dist p.1 p.2 := dist_pos.mpr hne
  have hPow : dist p.1 p.2^((m+3)-2)≤(B0*‖Z p‖)^((m+3)-2) :=
    pow_le_pow_left₀ (dist_nonneg) (hDistance p.1 hp.1 p.2 hp.2).2 _
  rw [hEq,abs_mul]
  calc
    _ ≤ max A 0*(C/‖Z p‖^((m+3)-2)) :=
      mul_le_mul hFactor hRes (abs_nonneg _) (le_max_right _ _)
    _ =(max A 0*C)/‖Z p‖^((m+3)-2) := by ring
    _ ≤((max A 0*C)*B0^((m+3)-2))/dist p.1 p.2^((m+3)-2) := by
      apply (div_le_div_iff₀ (pow_pos hNorm _) (pow_pos hDist _)).mpr
      exact (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by
        rw [mul_pow]
        ring)
    _ =M/dist p.1 p.2^((m+3)-2) := rfl

end WeightedCalderon.DistributionRegularity
