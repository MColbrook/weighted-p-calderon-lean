module
public import SourceSharedPhysicalNormalSide
public import SourceMetricNormalExtension
public import ParametricChartOpenImages
import Mathlib.Tactic

/-! True frontier face coordinates and open physical normal images. The
source IFT chart is restricted to ACTUAL flattened points in the original
chart target; no converse of an inverse-chart value identity is assumed.
Its exact coordinate image, physical endpoint, smooth inverse, same height,
face, Gauss block and physical side are all derived. This supplies local
open pieces for a compatible paired collar. New Codex AI;
attributed pinned source geometry, actual flow/IFT and topology are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def sourceFrontierFaceCoordinates (i : Fin A.N) (q : frontier Ω × ℝ) : X m × ℝ :=
  (flatProjection (A.chart i q.1),q.2)

def sourceFrontierChartDomain (i : Fin A.N) : Set (frontier Ω × ℝ) :=
  {q | (q.1 : X (m+1))∈(A.chart i).source}

omit [NeZero (m+1)] in
theorem sourceFrontierFaceCoordinates_continuous
    (i : Fin A.N) (he : ContDiff ℝ ∞ (fun z => A.chart i z)) :
    Continuous (sourceFrontierFaceCoordinates i) :=
  (continuous_flatProjection.comp (he.continuous.comp
    (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd

omit [NeZero (m+1)] in
theorem sourceFrontierFaceCoordinates_flat (i : Fin A.N) (q : frontier Ω × ℝ)
    (hq : q∈sourceFrontierChartDomain i) :
    flatEmbedding (sourceFrontierFaceCoordinates i q).1=A.chart i q.1 := by
  apply flatEmbedding_flatProjection_of_last_eq_zero
  simpa [PDE.Common.lastIndex,Fin.last] using
    (chartLastCoordinate_eq_zero_iff i hq).2 q.1.property

omit [NeZero (m+1)] in
theorem sourceFrontierFaceCoordinates_injOn (i : Fin A.N) :
    InjOn (sourceFrontierFaceCoordinates i) (sourceFrontierChartDomain i) := by
  intro u hu v hv h
  have hfeet := congrArg (fun q : X m × ℝ => flatEmbedding q.1) h
  rw [sourceFrontierFaceCoordinates_flat i u hu,sourceFrontierFaceCoordinates_flat i v hv] at hfeet
  have hphysical : (u.1 : X (m+1))=(v.1 : X (m+1)) := (A.chart i).injOn hu hv hfeet
  exact Prod.ext (Subtype.ext hphysical) (congrArg (fun q : X m × ℝ => q.2) h)

theorem exists_source_normal_open_image_chart
    (i : Fin A.N) (he : ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {r : ℝ} {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier Ω) r F) (hr : 0 < r)
    (x : frontier Ω) (hxi : (x : X (m+1))∈(A.chart i).source) :
    ∃ (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)))
      (S : Set (X m × ℝ)) (U : Set (frontier Ω × ℝ)),
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      IsOpen S ∧ S ⊆ e.source ∧ sourceFrontierFaceCoordinates i (x,0)∈S ∧
      IsOpen U ∧ (x,0)∈U ∧ U ⊆ sourceFrontierChartDomain i ∧
      sourceFrontierFaceCoordinates i '' U=S ∧
      (∀ q∈U,sourceBoundarySharedNormalEndpoint F g q=e (sourceFrontierFaceCoordinates i q)) ∧
      (∀ a b : ℝ,IsOpen (sourceBoundarySharedNormalEndpoint F g '' (U ∩ {q | q.2∈Ioo a b}))) ∧
      e (sourceFrontierFaceCoordinates i (x,0))=(x : X (m+1)) ∧
      EqOn (fun y => e (y,0)) (sourceSharedNormalFace i) {y | (y,0)∈e.source} ∧
      (∀ q∈e.source,
        metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
        ∀ v : X m,metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0) ∧
      (∀ q∈e.source,e q∈Ω ↔ 0 < q.2) := by
  obtain ⟨G,O,e,hG,hO,hpO,hFace,hCanonical,hpE,hEP,hPe,hfun,hsource,htarget,hE,hEi,hface,hblock,hside⟩ :=
    exists_source_shared_physical_normal_coordinates i he hs g hg hF hr x hxi x.property
  let C := sourceFrontierFaceCoordinates i
  let T : Set (X m × ℝ) := {q | flatEmbedding q.1∈(A.chart i).target}
  let S := e.source ∩ T
  let U := sourceFrontierChartDomain i ∩ C ⁻¹' S
  have hC : Continuous C := sourceFrontierFaceCoordinates_continuous i he
  have hT : IsOpen T := (A.chart i).open_target.preimage
    ((flatEmbeddingContinuousLinearMap (n := m)).continuous.comp continuous_fst)
  have hS : IsOpen S := e.open_source.inter hT
  have hU : IsOpen U :=
    ((A.chart i).open_source.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (hS.preimage hC)
  have hpT : C (x,0)∈T := by
    change flatEmbedding (C (x,0)).1∈(A.chart i).target
    rw [sourceFrontierFaceCoordinates_flat i (x,0) hxi]
    exact (A.chart i).map_source hxi
  have hpS : C (x,0)∈S := ⟨hpE,hpT⟩
  have hpU : (x,0)∈U := ⟨hxi,hpS⟩
  have hImage : C '' U=S := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq.2
    · intro hp
      have hpO : p.1∈O := (hsource hp.1).1
      let q : frontier Ω × ℝ := (⟨sourceSharedNormalFace i p.1,(hFace p.1 hpO).2⟩,p.2)
      have hCq : C q=p := by
        apply Prod.ext
        · change flatProjection (A.chart i ((A.chart i).symm (flatEmbedding p.1)))=p.1
          rw [(A.chart i).right_inv hp.2,flatProjection_flatEmbedding]
        · rfl
      refine ⟨q,⟨(hFace p.1 hpO).1,?_⟩,hCq⟩
      change C q∈S
      rwa [hCq]
  have hEq (q : frontier Ω × ℝ) (hq : q∈U) :
      sourceBoundarySharedNormalEndpoint F g q=e (C q) := by
    have hqO : (C q).1∈O := (hsource hq.2.1).1
    have hphys : sourceSharedNormalFace i (C q).1=(q.1 : X (m+1)) := by
      change (A.chart i).symm (flatEmbedding (C q).1)=_
      rw [sourceFrontierFaceCoordinates_flat i q hq.1,(A.chart i).left_inv hq.1]
    have hvel : sourceSharedNormalVelocity G i (C q).1=sourceBoundaryMetricNormal g q.1 := by
      calc
        _ =physicalChartMetricNormal g i (sourceSharedNormalFace i (C q).1) := hCanonical _ hqO
        _ =physicalChartMetricNormal g i q.1 := congrArg (physicalChartMetricNormal g i) hphys
        _ =sourceBoundaryMetricNormal g q.1 :=
          (sourceBoundaryMetricNormal_eq_chart g q.1 (hg.2 q.1 (mem_univ _)) i hq.1).symm
    rw [hfun]
    change geodesicEndpoint F ((0,(q.1 : X (m+1))),q.2 • sourceBoundaryMetricNormal g q.1)=
      geodesicEndpoint F ((0,sourceSharedNormalFace i (C q).1),
        (C q).2 • sourceSharedNormalVelocity G i (C q).1)
    rw [hphys,hvel]
    rfl
  have hGlobalE : ContDiff ℝ ∞ e := by
    rw [hfun]
    exact physicalParametricNormalEndpoint_smooth hF _ _
      (hs.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff)
      ((physical_chart_normal_velocity_smooth (fun z => (A.chart i).symm z) hs G hG (Fin.last m)).comp
        (flatEmbeddingContinuousLinearMap (n := m)).contDiff)
  refine ⟨e,S,U,hGlobalE,hEi,hS,(fun _ hp => hp.1),hpS,hU,hpU,(fun _ hq => hq.1),hImage,hEq,?_,hEP,hface,hblock,hside⟩
  intro a b
  exact isOpen_parametric_chart_time_image (sourceBoundarySharedNormalEndpoint F g) e C U S hS
    (fun _ hp => hp.1) hImage (fun _ => rfl) hEq a b

end WeightedCalderon.GreenSource
