module

public import ChartPhysicalComponent
public import NativeChartH2

/-!
# Actual original-minus-datum chart graph represents the physical weak component

The true affine H10 difference is constructed from the given U,H. Genuine
native base subtraction and quasi-measure-preserving chart transport turn
the actual eta*(U-f) chart-H2 base into eta*base(U-H). Actual graph
uniqueness/chain rule then identifies every compact chart-Jacobian H1
combination with the physical weak derivative of THAT SAME difference.
No unknown continuity, physical-gradient identity, derivative representative
or trace certificate is assumed. Author: Codex AI;
reuse the attributed actual native datum/base/pullback and weak chain rule.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_shifted_chart_H2_base_as_H10_difference {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (A.chart a).target)
    (U H : WkpSpaceOn n 1 2 Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f)
    (htrace : U-H ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y))) :
    (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM (⟨U-H,htrace⟩ : H10SpaceOn n Ω) ((A.chart a).symm y) := by
  let u : H10SpaceOn n Ω := ⟨U-H,htrace⟩
  have hbase : (baseCoordCLM u : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => wkpBaseCoordinateCLM U x-f x := by
    change (wkpBaseCoordinateCLM (U-H) : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM H),hH] with x hx hh
    simpa only [Pi.sub_apply,hh] using hx
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have hlocal : ∀ᵐ y ∂domainMeasure n E.target,
      baseCoordCLM u (E.symm y)=wkpBaseCoordinateCLM U (E.symm y)-f (E.symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hsource hbase)
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  filter_upwards [hW,ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hw hy hyupper
  rw [hw]
  by_cases hzero : η.toFun y=0
  · simp only [hzero,zero_mul]
  · have hyE : y ∈ E.target := by
      rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
      exact ⟨hη (subset_tsupport η.toFun hzero),hyupper⟩
    exact congrArg (fun z : ℝ => η.toFun y*z) (hy hyE).symm

 theorem actual_shifted_chart_combination_physical_component {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (η ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (A.chart a).target)
    (U H : WkpSpaceOn (m+1) 1 2 Ω) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω] f)
    (htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω))
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => η.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y)))
    {K : Set (EuclideanSpace ℝ (Fin (m+1)))} (hξ : tsupport ξ.toFun ⊆ K)
    (hcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1) (i : Fin (m+1)) :
    (wkpBaseCoordinateCLM (compactGradientCombination (chartCoordinateCutoffTest (A.chart a) he hei ξ i) W) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun y => ξ.toFun y*derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn (m+1) Ω) ((A.chart a).symm y) := by
  apply actual_chartJacobianCombination_physical_component A.isOpen.measurableSet (A.chart a) he hei
    (A.chart_target_bounded a) (A.chart_mem_iff_upper a) η ξ hη
      (⟨U-H,htrace⟩ : H10SpaceOn (m+1) Ω) W
  · exact actual_shifted_chart_H2_base_as_H10_difference A a η hη U H f hH htrace W hW
  · exact hξ
  · exact hcore

end WeightedCalderon.CriticalRegularity
