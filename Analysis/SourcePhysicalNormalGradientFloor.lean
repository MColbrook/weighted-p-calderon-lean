module
public import ChartGradientRange
public import ChartScalarSourceValueIdentity
import Mathlib.Tactic

/-! Genuine normal-component collar implies an ORIGINAL physical full-gradient floor.
The compact inverse-chart gradient budget is CONSTRUCTED before every state and
region. Actual SAME-graph H2 full-gradient matching and real forward QMP transfer
the native component lower bound; no physical floor or singular-value budget is
assumed. Codex AI; attributed accepted chart proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_physical_gradient_floor_of_native_component_floor
    {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKt : K⊆(A.chart a).target) :
    ∃ B : ℝ,0<B ∧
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
      ∀ (j : Fin n) (c : ℝ),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈O →
        c≤|wkpBaseCoordinateCLM (partialDerivCLM j (W+H)) y|) →
      ∀ᵐ x ∂domainMeasure n Ω,x∈(A.chart a).source → (A.chart a) x∈O →
        c/B≤‖wkpGradientCLM U x‖ := by
  obtain ⟨B,hB,hGeom⟩ :=
    exists_actual_compact_chart_gradient_range (A.chart a)
      (A.chart_contDiff a) (A.chart_symm_contDiff a) K hK hKt
  refine ⟨B,hB,?_⟩
  intro hΩb hEi f0 hf0 U G hG htrace ξ η hξ hξcore hηcore W hW H O hOK j c hComponent
  have hMatching := actual_chart_affine_H2_full_gradient_ae
    A hΩb a hEi f0 hf0 U G hG htrace ξ η hξ K hKt hξcore hηcore W hW
  have hHalf : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈O →
      c/B≤‖wkpGradientCLM U ((A.chart a).symm y)‖ := by
    filter_upwards [hMatching,hComponent,
      wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) (W+H))]
      with y hm hc hg hy
    have hCoordinate : |wkpBaseCoordinateCLM (partialDerivCLM j (W+H)) y|≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖ := by
      have hj : wkpBaseCoordinateCLM (partialDerivCLM j (W+H)) y=
          wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y j := by
        rw [native_first_field_base_eq_lower_coordinate]
        exact (hg j).symm
      rw [hj]
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y) j
    have hh := (hc hy).trans (hCoordinate.trans (hGeom y (hOK hy) _))
    rw [hm (hOK hy)] at hh
    apply (div_le_iff₀ hB).mpr
    nlinarith only [hh]
  have hPhysical := actual_forward_chart_halfspace_predicate_ae A a _ hHalf
  filter_upwards [hPhysical] with x hx hxS hxO
  have hh := hx hxS hxO
  simpa only [(A.chart a).left_inv hxS] using hh

end WeightedCalderon.CriticalRegularity
