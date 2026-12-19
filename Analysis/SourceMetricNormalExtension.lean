module
public import SourceIntrinsicMetricNormal
public import PhysicalChartNormalMetric
public import SmoothMetricExtension
import Mathlib.Tactic

/-! Genuine smooth local extensions and continuity of the ONE intrinsic
source metric normal. A true chart pullback metric is smoothly extended near
the actual boundary point. The resulting global physical velocity field is
smooth and agrees with the intrinsic normal on the physical frontier there.
Continuity of the whole-frontier normal and of its actual shared-flow endpoint
is derived from those local extensions, with no continuity certificate.
New Codex AI; attributed actual source-atlas, metric
extension and geodesic constructions retained. Uniform collar injectivity and
global metric extension are not conclusions of this file. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch SobolevSpace SobolevSpace.Trace.C1
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem exists_smooth_source_metric_normal_near_frontier
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (x : frontier Ω) :
    ∃ (M : X (m+1) → X (m+1)) (V : Set (X (m+1))),
      ContDiff ℝ ∞ M ∧ IsOpen V ∧ (x : X (m+1))∈V ∧
      ∀ y : frontier Ω,(y : X (m+1))∈V → M y=sourceBoundaryMetricNormal g y := by
  obtain ⟨i,hxi⟩ := exists_chart_source_of_mem_frontier x.property
  let ψ : X (m+1) → X (m+1) := fun z => (A.chart i).symm z
  let flatg := pullbackMetric g ψ
  have hflat : SmoothMetric (A.chart i).target flatg :=
    smoothMetric_pullbackMetric hg (hs i) (fun _ _ => mem_univ _)
      (fun y hy => chart_inverse_coordinateJacobian_det_ne_zero i y hy)
  obtain ⟨U,G,hU,hxU,hUT,hG,hMatch⟩ := ConductivityMetric.exists_global_smoothMetric_of_local
    (A.chart i).target (A.chart i).open_target flatg hflat (A.chart i x) ((A.chart i).map_source hxi)
  let M : X (m+1) → X (m+1) := fun y =>
    fderiv ℝ ψ (A.chart i y) (positiveCoordinateNormal G (Fin.last m) (A.chart i y))
  let V := (A.chart i).source ∩ (fun y => A.chart i y) ⁻¹' U
  have hM : ContDiff ℝ ∞ M :=
    (physical_chart_normal_velocity_smooth ψ (hs i) G hG (Fin.last m)).comp (he i)
  have hV : IsOpen V := (A.chart i).open_source.inter (hU.preimage (he i).continuous)
  refine ⟨M,V,hM,hV,⟨hxi,hxU⟩,?_⟩
  intro y hy
  have hyS : (y : X (m+1))∈(A.chart i).source := hy.1
  have hnormal : positiveCoordinateNormal G (Fin.last m) (A.chart i y)=
      positiveCoordinateNormal flatg (Fin.last m) (A.chart i y) := by
    simp only [positiveCoordinateNormal,inverseMetricColumn,hMatch hy.2]
  rw [sourceBoundaryMetricNormal_eq_chart g y (hg.2 y (mem_univ y)) i hyS]
  change fderiv ℝ ψ (A.chart i y) (positiveCoordinateNormal G (Fin.last m) (A.chart i y))=_
  rw [physicalChartMetricNormal]
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := Fin.ext (by simp [PDE.Common.lastIndex])
  simpa only [hlast,flatg,ψ] using congrArg (fderiv ℝ ψ (A.chart i y)) hnormal

theorem continuous_sourceBoundaryMetricNormal
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z)) :
    Continuous (sourceBoundaryMetricNormal (Ω := Ω) g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,V,hM,hV,hxV,hEq⟩ := exists_smooth_source_metric_normal_near_frontier g hg he hs x
  have hc : ContinuousAt (fun y : frontier Ω => M y) x :=
    (hM.continuous.comp continuous_subtype_val).continuousAt
  have hGerm : sourceBoundaryMetricNormal (Ω := Ω) g=ᶠ[𝓝 x] fun y => M y := by
    filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hxV] with y hy
    exact (hEq y hy).symm
  exact hc.congr_of_eventuallyEq hGerm

theorem continuous_sourceBoundarySharedNormalEndpoint
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    {K : Set (ℝ × X (m+1))} {r : ℝ}
    {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) K r F) :
    Continuous (sourceBoundarySharedNormalEndpoint (Ω := Ω) F g) := by
  have hn := continuous_sourceBoundaryMetricNormal g hg he hs
  exact hF.contDiff_endpoint.continuous.comp
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_snd.smul (hn.comp continuous_fst)))

theorem sourceBoundarySharedNormalEndpoint_rest
    (g : MetricField (m+1)) {r : ℝ}
    {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier Ω) r F)
    (x : frontier Ω) : sourceBoundarySharedNormalEndpoint F g (x,0)=(x : X (m+1)) := by
  unfold sourceBoundarySharedNormalEndpoint
  rw [zero_smul]
  exact hF.endpoint_rest ⟨mem_singleton _,x.property⟩

end WeightedCalderon.GreenSource
