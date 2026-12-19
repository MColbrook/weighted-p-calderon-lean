module
public import PhysicalNormalVelocity
public import PhysicalPositiveNormalUniqueness
public import SourceSharedBoundaryGeodesicFlow
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal
import Mathlib.Tactic

/-! Actual metric-unit inward normals agree on genuine source-chart overlaps.
The atlas supplies its proved positive conormal relation and both actual inverse
identities. Pullback positivity, physical unit length, tangential orthogonality
and inward sign are derived from those identities. Positive-unit-normal
uniqueness then gives equality of the initial physical velocities. Consequently
ONE shared physical geodesic flow has literally the same endpoint at the SAME
time in every chart. No normal-block, overlap, normal or flow certificate is
supplied. This does not yet construct local inverse normal charts or a global
collar. New Codex AI; uses the attributed pinned PDEAtlas
C1 conormal-orientation theorem and CalderonN metric/pullback definitions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Matrix CalderonN CalderonPatch SobolevSpace
open scoped Matrix ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0 < n)] [NeZero n] {Ω : Set (X n)}
variable [A : Boundary.C1ExtensionAtlas n Ω]

/-- The genuine chart-height covector at the physical point. -/
def physicalChartHeightDifferential (i : Fin A.N) (x : X n) : X n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (PDE.Common.lastIndex (n := n))).comp
    (fderiv ℝ (fun z => A.chart i z) x)

/-- The metric-unit inward normal computed in a genuine atlas chart. -/
def physicalChartMetricNormal (g : MetricField n) (i : Fin A.N) (x : X n) : X n :=
  fderiv ℝ (fun z => (A.chart i).symm z) (A.chart i x)
    (positiveCoordinateNormal (pullbackMetric g (fun z => (A.chart i).symm z))
      (PDE.Common.lastIndex (n := n)) (A.chart i x))

omit [NeZero n] in
theorem physical_chart_height_differentials_pos_smul
    (i j : Fin A.N) {x : X n}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source)
    (hxb : x ∈ frontier Ω) :
    ∃ a : ℝ,0 < a ∧ physicalChartHeightDifferential j x=
      a • physicalChartHeightDifferential i x := by
  obtain ⟨a,ha,he⟩ := Trace.C1.chartConormal_eq_pos_smul i j hxi hxj hxb
  refine ⟨a,ha,?_⟩
  have hdual := congrArg (InnerProductSpace.toDual ℝ (X n)) he
  simpa [Trace.C1.chartConormal,physicalChartHeightDifferential] using hdual

theorem physical_chart_pullback_posDef
    (g : MetricField n) (i : Fin A.N) {x : X n}
    (hxi : x ∈ (A.chart i).source) (hg : (g x).PosDef) :
    (pullbackMetric g (fun z => (A.chart i).symm z) (A.chart i x)).PosDef := by
  let B : X n →L[ℝ] X n := fderiv ℝ (fun z => (A.chart i).symm z) (A.chart i x)
  have hLeft := Trace.C1.fderiv_chart_comp_fderiv_chart_symm i hxi
  have hInj : Function.Injective B := by
    intro u v huv
    have he := congrArg (fderiv ℝ (fun z => A.chart i z) x) huv
    have hu := DFunLike.congr_fun hLeft u
    have hv := DFunLike.congr_fun hLeft v
    change fderiv ℝ (fun z => A.chart i z) x (B u)=u at hu
    change fderiv ℝ (fun z => A.chart i z) x (B v)=v at hv
    exact hu.symm.trans (he.trans hv)
  have hM : Function.Injective ((coordinateMatrix B).mulVec) := by
    intro u v huv
    let U : X n := WithLp.toLp 2 u
    let V : X n := WithLp.toLp 2 v
    have he : B U=B V := by
      ext k
      have hk := congrFun huv k
      simpa only [U,V,←coordinateMatrix_mulVec B] using hk
    exact congrArg WithLp.ofLp (hInj he)
  have hp : (g ((A.chart i).symm (A.chart i x))).PosDef := by
    rwa [(A.chart i).left_inv hxi]
  change ((coordinateMatrix B)ᵀ*g ((A.chart i).symm (A.chart i x))*coordinateMatrix B).PosDef
  rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hp.conjTranspose_mul_mul_same hM

theorem physical_chart_metric_normal_spec
    (g : MetricField n) (i : Fin A.N) {x : X n}
    (hxi : x ∈ (A.chart i).source) (hg : (g x).PosDef) :
    metricPair g x (physicalChartMetricNormal g i x) (physicalChartMetricNormal g i x)=1 ∧
      0 < physicalChartHeightDifferential i x (physicalChartMetricNormal g i x) ∧
      ∀ z : X n,physicalChartHeightDifferential i x z=0 →
        metricPair g x (physicalChartMetricNormal g i x) z=0 := by
  let F : X n → X n := fun z => (A.chart i).symm z
  let G : MetricField n := pullbackMetric g F
  let q : X n := A.chart i x
  let last : I n := PDE.Common.lastIndex (n := n)
  have hG : (G q).PosDef := physical_chart_pullback_posDef g i hxi hg
  have hLeft := Trace.C1.fderiv_chart_comp_fderiv_chart_symm i hxi
  have hRight := Trace.C1.fderiv_chart_symm_comp_fderiv_chart i hxi
  have hFq : F q=x := (A.chart i).left_inv hxi
  refine ⟨?_,?_,?_⟩
  · have he := physical_chart_normal_velocity_unit g G F q last hG rfl
    simpa only [hFq,physicalChartMetricNormal,F,G,q,last] using he
  · have he := physical_chart_normal_velocity_positive G F q last hG
      (fderiv ℝ (fun z => A.chart i z) x) hLeft
    exact he
  · intro z hz
    let w : X n := fderiv ℝ (fun y => A.chart i y) x z
    have hw : w last=0 := hz
    have hinv := DFunLike.congr_fun hRight z
    change fderiv ℝ F q w=z at hinv
    have he := physical_chart_normal_velocity_orthogonal g G F q last hG rfl w hw
    rw [hinv,hFq] at he
    exact he

theorem physical_chart_metric_normal_eq_on_overlap
    (g : MetricField n) (i j : Fin A.N) {x : X n}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source)
    (hxb : x ∈ frontier Ω) (hg : (g x).PosDef) :
    physicalChartMetricNormal g i x=physicalChartMetricNormal g j x := by
  obtain ⟨a,ha,hL⟩ := physical_chart_height_differentials_pos_smul i j hxi hxj hxb
  obtain ⟨hiU,hiN,hiT⟩ := physical_chart_metric_normal_spec g i hxi hg
  obtain ⟨hjU,hjN,hjT⟩ := physical_chart_metric_normal_spec g j hxj hg
  have hjNi : 0 < physicalChartHeightDifferential i x (physicalChartMetricNormal g j x) := by
    rw [hL] at hjN
    change 0 < a*physicalChartHeightDifferential i x (physicalChartMetricNormal g j x) at hjN
    by_contra! hn
    have hle := mul_nonpos_of_nonneg_of_nonpos ha.le hn
    linarith
  apply physical_metric_positive_unit_normal_unique g x hg
    (physicalChartHeightDifferential i x) _ _ hiU hjU hiN hjNi hiT
  intro z hz
  apply hjT z
  rw [hL]
  change a*physicalChartHeightDifferential i x z=0
  rw [hz,mul_zero]

theorem physical_shared_normal_endpoint_eq_on_overlap
    (g : MetricField n) (F : GeodesicPhase n → ℝ → GeodesicPhase n)
    (i j : Fin A.N) {x : X n}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source)
    (hxb : x ∈ frontier Ω) (hg : (g x).PosDef) (t : ℝ) :
    geodesicEndpoint F ((0,x),t • physicalChartMetricNormal g i x)=
      geodesicEndpoint F ((0,x),t • physicalChartMetricNormal g j x) := by
  rw [physical_chart_metric_normal_eq_on_overlap g i j hxi hxj hxb hg]

end WeightedCalderon.GreenSource
