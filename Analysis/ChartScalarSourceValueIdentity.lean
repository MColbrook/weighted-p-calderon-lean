module
public import SourceChartH2Identity
public import NativeChartDatumSign
import Mathlib.Tactic

/-! Actual scalar chart/source identities and forward AE transport.
The original affine source graph, its genuine localized halfspace pullback and
the actual smooth datum construct the scalar identity on the true cutoff-one
core. Genuine chartOnOmega QMP transports arbitrary halfspace predicates back
to physical source points. No boundary representative or value bound is assumed.
Codex AI; attributed pinned PDEAtlas chart QMP,
native graph/cutoff identities and accepted project scalar-source proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem actual_forward_chart_halfspace_predicate_ae {n : ℕ} [Fact (0<n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (P : EuclideanSpace ℝ (Fin n) → Prop)
    (hP : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),P y) :
    ∀ᵐ x ∂domainMeasure n Ω,x∈(A.chart a).source → P ((A.chart a) x) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have ht : E.target⊆HalfSpace.upper n := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact inter_subset_right
  have hlocal : ∀ᵐ x ∂domainMeasure n E.source,P ((A.chart a) x) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E)
      (A.chart_contDiff a) (A.chart_symm_contDiff a)).ae
        (ae_restrict_of_ae_restrict_of_subset ht hP)
  have himp := (ae_restrict_iff' E.open_source.measurableSet).mp hlocal
  filter_upwards [ae_restrict_of_ae himp,ae_restrict_mem (μ := volume) A.isOpen.measurableSet]
    with x hx hxΩ hxS
  exact hx ⟨hxS,hxΩ⟩

theorem actual_native_chart_affine_scalar_base_ae_on_core {n : ℕ} [Fact (0<n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G∈wkp0SubmoduleOn)
    (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξ : tsupport ξ.toFun⊆(A.chart a).target)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K⊆(A.chart a).target)
    (hξK : ∀ y∈K,ξ.toFun y=1) (hηK : ∀ y∈K,η.toFun y=1)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : lowerOrderCLM (by omega : 1≤2) W=
      (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n))) :
    let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈K →
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y=
        wkpBaseCoordinateCLM U ((A.chart a).symm y) := by
  intro H
  let u : H10SpaceOn n Ω := ⟨U-G,htrace⟩
  have hbase : (baseCoordCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-f0 x := by
    change (wkpBaseCoordinateCLM (U-G) : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hG]
      with x hx hg
    change (wkpBaseCoordinateCLM U-wkpBaseCoordinateCLM G) x=
      wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM G x at hx
    exact hx.trans (congrArg (fun t : ℝ => wkpBaseCoordinateCLM U x-t) hg)
  have hinv := actual_inverse_chart_source_predicate_ae A a _ hbase
  have hp := localizedHalfSpacePullbackCLM_base_ae A.isOpen.measurableSet
    (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
      (A.chart_mem_iff_upper a) ξ hξ u
  have hH := nativeChartDatumH2_base_ae (A.chart a) hEi f0 hf0 η
  have hSum : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y=
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) y+
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) y := by
    have hh := Lp.coeFn_add
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W))
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H))
    filter_upwards [hh] with y hy
    simpa only [map_add,Pi.add_apply] using hy
  filter_upwards [hSum,hp,hinv,hH,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hs hp hi hh hy hyK
  have hyT := hKt hyK
  have hxΩ : (A.chart a).symm y∈Ω := by
    apply ((A.chart_mem_iff_upper a) _ ((A.chart a).map_target hyT)).mpr
    simpa only [(A.chart a).right_inv hyT] using hy
  have hWbase : wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) y=
      baseCoordCLM (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξ u) y := by rw [hW];rfl
  have hη : η y=1 := hηK y hyK
  rw [hs,hWbase,hp,hξK y hyK,one_mul,indicator_of_mem hxΩ,hi hyT,hh,hη,one_mul]
  ring

end WeightedCalderon.CriticalRegularity
