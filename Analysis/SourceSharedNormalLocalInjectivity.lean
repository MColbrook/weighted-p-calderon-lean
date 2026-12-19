module
public import SourceSharedPhysicalNormalSide
public import SourceMetricNormalExtension
import Mathlib.Tactic

/-! Genuine local injectivity and physical side of the ONE intrinsic shared
normal endpoint, derived from the actual source IFT charts. A true atlas face
coordinate is injective on its actual source; the proved canonical velocity
agreement identifies the intrinsic endpoint with the constructed local chart.
No local injectivity, normal matching, side or boundary continuity certificate
is supplied. New Codex AI; attributed source-atlas,
shared-flow, metric-normal and actual IFT constructions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem exists_source_shared_normal_local_injective_neighborhood
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ∀ i : Fin A.N,ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    {r : ℝ} {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier Ω) r F) (hr : 0 < r)
    (x : frontier Ω) :
    ∃ U : Set (frontier Ω × ℝ),IsOpen U ∧ (x,0)∈U ∧
      InjOn (sourceBoundarySharedNormalEndpoint F g) U ∧
      ∀ q∈U,sourceBoundarySharedNormalEndpoint F g q∈Ω ↔ 0 < q.2 := by
  obtain ⟨i,hxi⟩ := exists_chart_source_of_mem_frontier x.property
  obtain ⟨G,O,e,hG,hO,hpO,hFace,hCanonical,hpE,hEP,hPe,hfun,hsource,htarget,hE,hEi,hface,hblock,hside⟩ :=
    exists_source_shared_physical_normal_coordinates i (he i) (hs i) g hg hF hr x hxi x.property
  let C : frontier Ω × ℝ → X m × ℝ := fun q => (flatProjection (A.chart i q.1),q.2)
  have hC : Continuous C :=
    (continuous_flatProjection.comp ((he i).continuous.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd
  let U : Set (frontier Ω × ℝ) :=
    {q | (q.1 : X (m+1))∈(A.chart i).source} ∩ C ⁻¹' e.source
  have hU : IsOpen U :=
    ((A.chart i).open_source.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (e.open_source.preimage hC)
  have hflat (q : frontier Ω × ℝ) (hq : (q.1 : X (m+1))∈(A.chart i).source) :
      flatEmbedding (C q).1=A.chart i q.1 := by
    apply flatEmbedding_flatProjection_of_last_eq_zero
    simpa [PDE.Common.lastIndex,Fin.last] using
      (chartLastCoordinate_eq_zero_iff i hq).2 q.1.property
  have hEq (q : frontier Ω × ℝ) (hq : q∈U) :
      sourceBoundarySharedNormalEndpoint F g q=e (C q) := by
    have hqO : (C q).1∈O := (hsource hq.2).1
    have hphys : sourceSharedNormalFace i (C q).1=(q.1 : X (m+1)) := by
      change (A.chart i).symm (flatEmbedding (C q).1)=_
      rw [hflat q hq.1,(A.chart i).left_inv hq.1]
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
  refine ⟨U,hU,⟨hxi,hpE⟩,?_,?_⟩
  · intro u hu v hv huv
    have hEndpoints : e (C u)=e (C v) := (hEq u hu).symm.trans (huv.trans (hEq v hv))
    have hcoords : C u=C v := e.injOn hu.2 hv.2 hEndpoints
    have hfeet := congrArg (fun q : X m × ℝ => flatEmbedding q.1) hcoords
    rw [hflat u hu.1,hflat v hv.1] at hfeet
    have hphysical : (u.1 : X (m+1))=(v.1 : X (m+1)) := (A.chart i).injOn hu.1 hv.1 hfeet
    exact Prod.ext (Subtype.ext hphysical) (congrArg (fun q : X m × ℝ => q.2) hcoords)
  · intro q hq
    rw [hEq q hq]
    exact hside (C q) hq.2

end WeightedCalderon.GreenSource
