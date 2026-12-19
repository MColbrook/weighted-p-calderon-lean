module
public import ChartH1PhysicalGradient
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.LocalizedZeroTrace
/-! The SAME original H10 state has a genuine chart H10 pullback and physical
weak-gradient reading on any true cutoff plateau. No scalar/vector PDE is
assumed. The native zero-trace pullback and actual chain rule are reused.
This factors the state part without changing the frozen vector-state theorem. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_H10_chart_scalar_state_on_plateau
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (U : H10SpaceOn n Ω)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξ : tsupport ξ.toFun⊆(A.chart a).target)
    (W : Set (EuclideanSpace ℝ (Fin n))) (hW : W⊆(A.chart a).target)
    (hcore : ∀ y∈W,ξ.toFun =ᶠ[nhds y] 1) :
    ∃ Z : H10SpaceOn n (HalfSpace.upper n),
      Z=localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a)
        (A.chart_target_bounded a) (A.chart_mem_iff_upper a) ξ hξ U ∧
      ((wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y => ξ.toFun y*wkpBaseCoordinateCLM
            (U : WkpSpaceOn n 1 2 Ω) ((A.chart a).symm y)) ∧
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈W →
        chartGradientMap (A.chart a) y
          (wkpGradientCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y)=
          WithLp.toLp 2 (fun j => derivCoordCLM j U ((A.chart a).symm y)) := by
  classical
  let Z := localizedHalfSpacePullbackCLM A.isOpen.measurableSet
    (A.chart_contDiff a) (A.chart_symm_contDiff a)
    (A.chart_target_bounded a) (A.chart_mem_iff_upper a) ξ hξ U
  have hbase :
      (wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y => ξ.toFun y*wkpBaseCoordinateCLM
            (U : WkpSpaceOn n 1 2 Ω) ((A.chart a).symm y) := by
    filter_upwards [localizedHalfSpacePullbackCLM_base_ae A.isOpen.measurableSet
      (A.chart_contDiff a) (A.chart_symm_contDiff a)
      (A.chart_target_bounded a) (A.chart_mem_iff_upper a) ξ hξ U,
      ae_restrict_mem (HalfSpace.measurableSet_upper n)] with y hy hyUpper
    change wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y=
      ξ.toFun y*Ω.indicator
        (wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 Ω)) ((A.chart a).symm y) at hy
    rw [hy]
    by_cases hzero : ξ.toFun y=0
    · simp only [hzero,zero_mul]
    · have hyt := hξ (subset_tsupport ξ.toFun hzero)
      have hySource := (A.chart a).map_target hyt
      have hyΩ : (A.chart a).symm y∈Ω :=
        (A.chart_mem_iff_upper a _ hySource).mpr (by
          simpa only [(A.chart a).right_inv hyt] using hyUpper)
      rw [Set.indicator_of_mem hyΩ]
  have hgradient := actual_chartGradientMap_H1_component_ae_on_core A a ξ
    (U : WkpSpaceOn n 1 2 Ω)
    (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) hbase hcore
  refine ⟨Z,rfl,hbase,?_⟩
  filter_upwards [hgradient] with y hy hyW
  exact hy (hW hyW) hyW

end WeightedCalderon.CriticalRegularity
