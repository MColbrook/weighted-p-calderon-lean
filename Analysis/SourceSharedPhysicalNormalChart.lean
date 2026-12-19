module
public import PhysicalParametricNormalChart
public import PhysicalChartNormalCoherence
public import PhysicalChartNormalMetric
public import SmoothMetricExtension
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Area
import Mathlib.Tactic

/-! Source atlas specialization of the shared PHYSICAL geodesic factory.
A genuine smooth inverse chart supplies the parametrized face. Its actual
pullback metric is extended near the face point, so the computed physical
normal is globally smooth while agreeing with the unique source normal on the
whole chosen face patch. The actual derivative and scalar transversality
instantiate the proved IFT. The chart retains the SAME physical flow formula,
fixes its true face, has a smooth inverse and the literal unit/orthogonal
geodesic block. No flow, local inverse, unit normal, overlap or metric-block
certificate is supplied. Physical side and global collar gluing remain later
steps. New Codex AI, reusing the attributed pinned atlas,
metric extension, geodesic endpoint and first-variation constructions. -/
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

def sourceSharedNormalFace (i : Fin A.N) (y : X m) : X (m+1) :=
  (A.chart i).symm (flatEmbedding y)

def sourceSharedNormalVelocity (G : MetricField (m+1)) (i : Fin A.N) (y : X m) : X (m+1) :=
  fderiv ℝ (fun z => (A.chart i).symm z) (flatEmbedding y)
    (positiveCoordinateNormal G (Fin.last m) (flatEmbedding y))

theorem exists_source_shared_physical_normal_chart
    (i : Fin A.N) (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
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
      ∀ q∈e.source,
        metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
        ∀ v : X m,metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0 := by
  dsimp only
  let ψ : X (m+1) → X (m+1) := fun z => (A.chart i).symm z
  let flatg := pullbackMetric g ψ
  let p := flatProjection (A.chart i P)
  have hq0 : (A.chart i P) (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  have hflatp : flatEmbedding p=A.chart i P := flatEmbedding_flatProjection_of_last_eq_zero hq0
  have hflat : SmoothMetric (A.chart i).target flatg :=
    smoothMetric_pullbackMetric hg hs (fun _ _ => mem_univ _)
      (fun y hy => chart_inverse_coordinateJacobian_det_ne_zero i y hy)
  obtain ⟨V,G,hV,hqV,hVT,hG,hEq⟩ := ConductivityMetric.exists_global_smoothMetric_of_local
    (A.chart i).target (A.chart i).open_target flatg hflat (A.chart i P) ((A.chart i).map_source hPs)
  let O : Set (X m) := flatEmbedding ⁻¹' V
  let φ : X m → X (m+1) := sourceSharedNormalFace i
  let ν : X m → X (m+1) := sourceSharedNormalVelocity G i
  have hO : IsOpen O := hV.preimage (isometry_flatEmbedding (n := m)).continuous
  have hpO : p∈O := by change flatEmbedding p∈V; rwa [hflatp]
  have hφ : ContDiff ℝ ∞ φ := hs.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  have hν : ContDiff ℝ ∞ ν :=
    (physical_chart_normal_velocity_smooth ψ hs G hG (Fin.last m)).comp
      (flatEmbeddingContinuousLinearMap (n := m)).contDiff
  have hφD (y : X m) : fderiv ℝ φ y=
      (fderiv ℝ ψ (flatEmbedding y)).comp (flatEmbeddingContinuousLinearMap (n := m)) := by
    exact ((hs.differentiable (by simp) (flatEmbedding y)).hasFDerivAt.comp y
      (flatEmbeddingContinuousLinearMap (n := m)).hasFDerivAt).fderiv
  have hFace (y : X m) (hy : y∈O) : φ y∈(A.chart i).source ∩ frontier Ω := by
    have hyT : flatEmbedding y∈(A.chart i).target := hVT hy
    refine ⟨(A.chart i).map_target hyT,?_⟩
    apply (chartLastCoordinate_eq_zero_iff i ((A.chart i).map_target hyT)).1
    rw [(A.chart i).right_inv hyT]
    exact flatEmbedding_apply_last y
  have hK (y : X m) (hy : y∈O) : ((0 : ℝ),φ y)∈({0} : Set ℝ) ×ˢ frontier Ω :=
    ⟨mem_singleton _,(hFace y hy).2⟩
  have hMatch (y : X m) (hy : y∈O) : G (flatEmbedding y)=pullbackMetric g ψ (flatEmbedding y) := hEq hy
  have hCanonical (y : X m) (hy : y∈O) : ν y=physicalChartMetricNormal g i (φ y) := by
    have hyT : flatEmbedding y∈(A.chart i).target := hVT hy
    have hcoord : A.chart i (φ y)=flatEmbedding y := (A.chart i).right_inv hyT
    have hN : positiveCoordinateNormal G (Fin.last m) (flatEmbedding y)=
        positiveCoordinateNormal (pullbackMetric g ψ) (Fin.last m) (flatEmbedding y) := by
      simp only [positiveCoordinateNormal,inverseMetricColumn,hMatch y hy]
    change fderiv ℝ ψ (flatEmbedding y) (positiveCoordinateNormal G (Fin.last m) (flatEmbedding y))=_
    rw [physicalChartMetricNormal,hcoord]
    have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := Fin.ext (by simp [PDE.Common.lastIndex])
    simpa only [hlast,ψ] using congrArg (fderiv ℝ ψ (flatEmbedding y)) hN
  have hUnit (y : X m) (hy : y∈O) : metricPair g (φ y) (ν y) (ν y)=1 :=
    physical_chart_normal_velocity_unit g G ψ (flatEmbedding y) (Fin.last m)
      (hG.2 _ (mem_univ _)) (hMatch y hy)
  have hOrth (y : X m) (hy : y∈O) (v : X m) :
      metricPair g (φ y) (ν y) (fderiv ℝ φ y v)=0 := by
    rw [hφD y]
    exact physical_chart_normal_velocity_orthogonal g G ψ (flatEmbedding y) (Fin.last m)
      (hG.2 _ (mem_univ _)) (hMatch y hy) (flatEmbedding v) (flatEmbedding_apply_last v)
  let B := fderiv ℝ ψ (flatEmbedding p)
  have hB : Function.Bijective B := by
    have hL := fderiv_chart_comp_fderiv_chart_symm i hPs
    have hinj : Function.Injective B := by
      intro u v huv
      have he := congrArg (fderiv ℝ (fun z => A.chart i z) P) huv
      have hu := DFunLike.congr_fun hL u
      have hv := DFunLike.congr_fun hL v
      rw [←hflatp] at hu hv
      change fderiv ℝ (fun z => A.chart i z) P (B u)=u at hu
      change fderiv ℝ (fun z => A.chart i z) P (B v)=v at hv
      exact hu.symm.trans (he.trans hv)
    exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  let s := positiveCoordinateNormal G (Fin.last m) (flatEmbedding p)
  have hsN : s (Fin.last m)≠0 :=
    (positiveCoordinateNormal_transverse G (hG.2 _ (mem_univ _)) (Fin.last m)).ne'
  obtain ⟨e₀,hp₀,he₀fun,he₀O,he₀p,hPe₀,hE₀,hE₀i,hE₀face⟩ :=
    exists_parametric_physical_normal_chart hF hr φ ν hφ hν O hO hK p hpO B hB s hsN (hφD p) rfl
  let f := physicalParametricNormalEndpoint F φ ν
  have hf : ContDiff ℝ ∞ f := physicalParametricNormalEndpoint_smooth hF φ ν hφ hν
  have hφp : φ p=P := by
    change (A.chart i).symm (flatEmbedding p)=P
    rw [hflatp,(A.chart i).left_inv hPs]
  let J := {q : X m × ℝ | ‖q.2 • ν q.1‖ < r} ∩ f ⁻¹' (A.chart i).source
  have hJ : IsOpen J :=
    (isOpen_lt ((continuous_snd.smul (hν.continuous.comp continuous_fst)).norm) continuous_const).inter
      ((A.chart i).open_source.preimage hf.continuous)
  have hpJ : (p,0)∈J := ⟨by
    change ‖(0 : ℝ) • ν p‖ < r
    simpa only [zero_smul,norm_zero] using hr,by
    change physicalParametricNormalEndpoint F φ ν (p,0)∈(A.chart i).source
    rw [physicalParametricNormalEndpoint_rest hF φ ν p (hK p hpO),hφp]
    exact hPs⟩
  let e := e₀.restr J
  have heS : e.source=e₀.source ∩ J := e₀.restr_source' J hJ
  have hefun : (e : X m × ℝ → X (m+1))=f := he₀fun
  have hpE : (p,0)∈e.source := heS.symm ▸ ⟨hp₀,hpJ⟩
  have heP : e (p,0)=P := he₀p.trans hφp
  refine ⟨G,O,e,hG,hO,hpO,hFace,hCanonical,hpE,heP,?_,hefun,?_,?_,?_,?_,?_,?_⟩
  · simpa only [heP] using e.map_source hpE
  · intro q hq
    exact he₀O (show q∈e₀.source ∩ J from heS ▸ hq).1
  · intro y hy
    have hx := (show e.symm y∈e₀.source ∩ J from heS ▸ e.map_target hy).2.2
    have hexy := e.right_inv hy
    rw [hefun] at hexy
    change f (e.symm y)∈(A.chart i).source at hx
    rwa [hexy] at hx
  · exact hE₀.mono (fun _ hq => (show _∈e₀.source ∩ J from heS ▸ hq).1)
  · exact hE₀i.mono (fun _ hq => hq.1)
  · intro y hy
    exact hE₀face (show (y,0)∈e₀.source ∩ J from heS ▸ hy).1
  · intro q hq
    have hq₀ := (show q∈e₀.source ∩ J from heS ▸ hq)
    have hqO := (he₀O hq₀.1).1
    have hblock := physicalParametricNormalEndpoint_unit_orthogonal hg hF hr φ ν hφ hν
      O hO hK hUnit hOrth q.1 hqO q.2 hq₀.2.1
    rw [hefun]
    exact hblock

end WeightedCalderon.GreenSource
