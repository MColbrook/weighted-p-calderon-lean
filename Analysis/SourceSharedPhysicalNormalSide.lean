module
public import SourceSharedPhysicalNormalChart
public import ParametricHeightSide
import Mathlib.Tactic

/-! The shared actual physical normal chart has the correct physical inward
side. The true source chart-height is zero along the actual boundary face, and
its transverse derivative is strictly positive by the canonical source-normal
specification. The real mean-value sign lemma constructs the local side
relation. Restriction retains the exact same-F endpoint expression, smooth
inverse, actual face and geodesic block. New Codex AI;
all attributed source atlas, metric, flow and mean-value foundations retained.
No physical side, inverse, normal block or boundary regularity certificate is
an input. Global uniform collar injectivity is still separate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem exists_source_shared_physical_normal_coordinates
    (i : Fin A.N) (he : ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {r : ℝ} {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) (({0} : Set ℝ) ×ˢ frontier Ω) r F) (hr : 0 < r)
    (P : X (m+1)) (hPs : P∈(A.chart i).source) (hPb : P∈frontier Ω) :
    let p := flatProjection (A.chart i P)
    ∃ (G : MetricField (m+1)) (O : Set (X m))
      (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1))),
      SmoothMetric univ G ∧ IsOpen O ∧ p∈O ∧
      (∀ y∈O,sourceSharedNormalFace i y∈(A.chart i).source ∩ frontier Ω) ∧
      (∀ y∈O,sourceSharedNormalVelocity G i y=
        physicalChartMetricNormal g i (sourceSharedNormalFace i y)) ∧
      (p,0)∈e.source ∧ e (p,0)=P ∧ P∈e.target ∧
      (e : X m × ℝ → X (m+1))=physicalParametricNormalEndpoint F
        (sourceSharedNormalFace i) (sourceSharedNormalVelocity G i) ∧
      e.source ⊆ O ×ˢ (univ : Set ℝ) ∧ e.target ⊆ (A.chart i).source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn (fun y => e (y,0)) (sourceSharedNormalFace i) {y | (y,0)∈e.source} ∧
      (∀ q∈e.source,
        metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
        ∀ v : X m,metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0) ∧
      (∀ q∈e.source,e q∈Ω ↔ 0 < q.2) := by
  dsimp only
  let p := flatProjection (A.chart i P)
  obtain ⟨G,O,e₀,hG,hO,hpO,hFace,hCanonical,hpE,hEP,hPe,hfun,hsource,htarget,hE,hEi,hface,hblock⟩ :=
    exists_source_shared_physical_normal_chart i hs g hg hF hr P hPs hPb
  let φ : X m → X (m+1) := sourceSharedNormalFace i
  let ν : X m → X (m+1) := sourceSharedNormalVelocity G i
  let f := physicalParametricNormalEndpoint F φ ν
  have hf : ContDiff ℝ ∞ f := physicalParametricNormalEndpoint_smooth hF φ ν
    (hs.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff)
    ((physical_chart_normal_velocity_smooth (fun z => (A.chart i).symm z) hs G hG (Fin.last m)).comp
      (flatEmbeddingContinuousLinearMap (n := m)).contDiff)
  have hφ : ContDiff ℝ ∞ φ := hs.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  have hν : ContDiff ℝ ∞ ν :=
    (physical_chart_normal_velocity_smooth (fun z => (A.chart i).symm z) hs G hG (Fin.last m)).comp
      (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  have hφp : φ p=P := (hface hpE).symm.trans hEP
  have hK (y : X m) (hy : y∈O) : ((0 : ℝ),φ y)∈({0} : Set ℝ) ×ˢ frontier Ω :=
    ⟨mem_singleton _,(hFace y hy).2⟩
  let H : X m × ℝ → ℝ := fun q => (A.chart i (f q)) (Fin.last m)
  have hH : ContDiff ℝ ∞ H := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).contDiff.comp (he.comp hf)
  have hzero (y : X m) (hy : y∈O) : H (y,0)=0 := by
    change (A.chart i (physicalParametricNormalEndpoint F φ ν (y,0))) (Fin.last m)=0
    rw [physicalParametricNormalEndpoint_rest hF φ ν y (hK y hy)]
    simpa [PDE.Common.lastIndex,Fin.last] using
      (chartLastCoordinate_eq_zero_iff i (hFace y hy).1).2 (hFace y hy).2
  have hpositive : 0 < fderiv ℝ H (p,0) (0,1) := by
    let L := (fderiv ℝ φ p).comp (ContinuousLinearMap.fst ℝ (X m) ℝ)+
      (ContinuousLinearMap.snd ℝ (X m) ℝ).smulRight (ν p)
    have hfD : HasFDerivAt f L (p,0) :=
      physicalParametricNormalEndpoint_hasFDerivAt hF hr φ ν hφ hν O hO hK p hpO
    have hf0 : f (p,0)=P := (physicalParametricNormalEndpoint_rest hF φ ν p (hK p hpO)).trans hφp
    have hc : HasFDerivAt (fun z => A.chart i z)
        (fderiv ℝ (fun z => A.chart i z) P) (f (p,0)) := by
      rw [hf0]
      exact (he.differentiable (by simp) P).hasFDerivAt
    have hHD : HasFDerivAt H
        ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).comp
          ((fderiv ℝ (fun z => A.chart i z) P).comp L)) (p,0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).hasFDerivAt.comp (p,0) (hc.comp (p,0) hfD)
    have hn : 0 < physicalChartHeightDifferential i P (ν p) := by
      have hνp : ν p=physicalChartMetricNormal g i P := by
        calc ν p=physicalChartMetricNormal g i (φ p) := hCanonical p hpO
             _ =physicalChartMetricNormal g i P := congrArg (physicalChartMetricNormal g i) hφp
      rw [hνp]
      exact (physical_chart_metric_normal_spec g i hPs (hg.2 P (mem_univ P))).2.1
    have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := Fin.ext (by simp [PDE.Common.lastIndex])
    rw [hHD.fderiv]
    change 0 < (fderiv ℝ (fun z => A.chart i z) P (fderiv ℝ φ p 0+(1 : ℝ) • ν p)) (Fin.last m)
    rw [map_zero,one_smul,zero_add]
    dsimp only [physicalChartHeightDifferential,ContinuousLinearMap.comp_apply] at hn
    rw [hlast] at hn
    change 0 < (fderiv ℝ (fun z => A.chart i z) P (ν p)) (Fin.last m) at hn
    exact hn
  obtain ⟨V,hVgood,hV,hpV⟩ := eventually_nhds_iff.mp
    (parametric_height_same_sign_near_zero_face H hH O hO p hpO hzero hpositive)
  let e := e₀.restr V
  have heS : e.source=e₀.source ∩ V := e₀.restr_source' V hV
  have hpNew : (p,0)∈e.source := heS.symm ▸ ⟨hpE,hpV⟩
  have hefun : (e : X m × ℝ → X (m+1))=f := hfun
  have heP : e (p,0)=P := hEP
  refine ⟨G,O,e,hG,hO,hpO,hFace,hCanonical,hpNew,hEP,?_,hefun,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [heP] using e.map_source hpNew
  · intro q hq
    exact hsource (show q∈e₀.source ∩ V from heS ▸ hq).1
  · intro y hy
    exact htarget hy.1
  · exact hE.mono (fun _ hq => (show _∈e₀.source ∩ V from heS ▸ hq).1)
  · exact hEi.mono (fun _ hq => hq.1)
  · intro y hy
    exact hface (show (y,0)∈e₀.source ∩ V from heS ▸ hy).1
  · intro q hq
    exact hblock q (show q∈e₀.source ∩ V from heS ▸ hq).1
  · intro q hq
    have hq' := (show q∈e₀.source ∩ V from heS ▸ hq)
    have hsign := (hVgood q hq'.2).1
    have hphys : e q∈(A.chart i).source := htarget (e₀.map_source hq'.1)
    have hheight := chartLastCoordinate_pos_iff i hphys
    have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := Fin.ext (by simp [PDE.Common.lastIndex])
    rw [hlast,hefun] at hheight
    rw [hefun]
    exact hheight.symm.trans hsign

end WeightedCalderon.GreenSource
