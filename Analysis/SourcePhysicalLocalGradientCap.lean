module
public import SourceChartComponentNorm
public import ChartFullGradientMatching
public import ChartScalarSourceValueIdentity
import Mathlib.Tactic

/-! A genuine local physical weak-gradient cap for the SAME source chart graph.
The compact chart/component conversion constructs its multiplier before every
state, amplitude and region. Actual H2 full-gradient matching and genuine
forward-chart QMP transfer the native component caps to the ORIGINAL physical
H1 weak gradient. No physical local cap or representative identity is assumed.
Codex AI; accepted native/chart proofs reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_physical_local_gradient_cap
    {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω)
    (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKt : K⊆(A.chart a).target) :
    ∃ C : ℝ,0<C ∧ 1≤C ∧
      ∀ (hΩb : Bornology.IsBounded Ω)
      (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
      (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
      (U G : WkpSpaceOn n 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
      (hξ : tsupport ξ.toFun⊆(A.chart a).target),
      (∀ y∈K,ξ.toFun=ᶠ[nhds y] 1) →
      (∀ y∈K,η.toFun=ᶠ[nhds y] 1) →
      ∀ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
          (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n)) →
      let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
      ∀ (O : Set (EuclideanSpace ℝ (Fin n))),O⊆K →
      ∀ M : ℝ,0≤M →
      (∀ i,∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈O →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤M) →
      ∀ᵐ x ∂domainMeasure n Ω,x∈(A.chart a).source → (A.chart a) x∈O →
        ‖wkpGradientCLM U x‖≤C*M := by
  obtain ⟨C,hC,hC1,hCap⟩ :=
    exists_actual_chart_physical_cap_of_component_caps (A.chart a)
      (A.chart_contDiff a) (A.chart_symm_contDiff a) K hK hKt
  refine ⟨C,hC,hC1,?_⟩
  intro hΩb hEi f0 hf0 U G hG htrace ξ η hξ hξcore hηcore W hW H O hOK M hM hComponents
  let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨HalfSpace.upper n,HalfSpace.isOpen_upper n⟩
  let Z := W+H
  have hField : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      (nativeH1GradientField D Z).val (baseIndex n 1) y=
        wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) Z) y := by
    filter_upwards [ae_all_iff.mpr (nativeH1GradientField_component_ae D Z),
      wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) Z)] with y hf hg
    apply PiLp.ext
    intro i
    rw [hf i,native_first_field_base_eq_lower_coordinate]
    exact (hg i).symm
  have hNative := hCap D Z O hOK M hM hComponents
  have hMatching := actual_chart_affine_H2_full_gradient_ae
    A hΩb a hEi f0 hf0 U G hG htrace ξ η hξ K hKt hξcore hηcore W hW
  have hHalf : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈O →
      ‖wkpGradientCLM U ((A.chart a).symm y)‖≤C*M := by
    filter_upwards [hField,hNative,hMatching] with y hf hc hm hy
    have hh := hc hy
    rw [hf,hm (hOK hy)] at hh
    exact hh
  have hPhysical := actual_forward_chart_halfspace_predicate_ae A a _ hHalf
  filter_upwards [hPhysical] with x hx hxS hxO
  have hh := hx hxS hxO
  simpa only [(A.chart a).left_inv hxS] using hh

end WeightedCalderon.CriticalRegularity
