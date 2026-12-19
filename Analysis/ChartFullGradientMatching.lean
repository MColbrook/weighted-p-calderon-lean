module

public import ChartClassicalDatum
public import ChartAffineStateIdentity
public import ShiftedChartWeakFlux

/-! True FULL gradient matching for actual H2 affine chart pieces.
The unknown is only an actual physical H1 state. Its genuine smooth
datum value and zero-trace difference give the physical affine gradient
by weak uniqueness. The actual localized pullback chain and genuine
inverse-chart QMP transfer identify the shifted target gradient. The
CONSTRUCTED smooth datum H2 graph adds back its classical chart gradient;
the actual inverse derivative cancellation proves full physical gradient
agreement on ONE common AE core. No unknown classical derivative, chart
gradient or boundary evaluation is supplied. The actual H2 chart-piece
lower-graph identity is an explicit intermediate input, to be discharged
by the source H2 constructor. Reuse attributed native datum/pullback/QMP
proofs and real Lp addition. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem actual_chart_affine_H2_full_gradient_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A.N) (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A.chart a).target)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W=
      (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
        (A.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn n Ω) :
          WkpSpaceOn n 1 2 (HalfSpace.upper n))) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
      chartGradientMap (A.chart a) y
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2)
          (W+nativeChartDatumH2 (A.chart a) hEi f0 hf0 η)) y)=
            wkpGradientCLM U ((A.chart a).symm y) := by
  let E := A.chart a
  let u : H10SpaceOn n Ω := ⟨U-G,htrace⟩
  let H := nativeChartDatumH2 E hEi f0 hf0 η
  let P := localizedHalfSpacePullbackCLM A.isOpen.measurableSet
    (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
      (A.chart_mem_iff_upper a) ξ hξtarget u
  have hShift := actual_native_affine_gradient_ae A.isOpen hΩb f0 hf0 U G hG
  have hSourceRows : ∀ᵐ x ∂domainMeasure n Ω,∀ i : Fin n,
      wkpGradientCLM (U-G) x i=derivCoordCLM i u x := by
    filter_upwards [wkpGradientCLM_apply_ae (U-G)] with x hx i
    exact hx i
  have hShiftInv := actual_inverse_chart_source_predicate_ae A a _ hShift
  have hRowsInv := actual_inverse_chart_source_predicate_ae A a _ hSourceRows
  have hChart := chartGradientMap_localizedPullback_ae_on_core A.isOpen.measurableSet E
    (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
      (A.chart_mem_iff_upper a) ξ hξtarget u hξcore
  have hAdd : wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H))=
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)+
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) := by
    rw [map_add,map_add]
  filter_upwards [hChart,hShiftInv,hRowsInv,nativeChartDatumH2_gradient_ae E hEi f0 hf0 η,
    Lp.coeFn_add (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H))] with y hc hs hr hh ha hy
  have hyE : y ∈ E.target := hKt hy
  have hWp : wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y=
      Lp.euclideanTuple (fun i => derivCoordCLM i P) y := by
    rw [hW]
    rfl
  have hPphysical : chartGradientMap E y (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y)=
      wkpGradientCLM (U-G) (E.symm y) := by
    rw [hWp,hc hy]
    exact PiLp.ext (fun i => (hr hyE i).symm)
  have hdatum : gradient (fun z => η z*f0 (E.symm z)) y=
      gradient (fun z => f0 (E.symm z)) y := by
    have heq : (fun z => η z*f0 (E.symm z)) =ᶠ[nhds y] (fun z => f0 (E.symm z)) := by
      filter_upwards [hηcore y hy] with z hz
      have hz' : η z=1 := hz
      rw [hz',one_mul]
    exact heq.gradient_eq
  change chartGradientMap E y
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) y)=_
  rw [hAdd,ha]
  change chartGradientMap E y
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y+
      wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) y)=_
  rw [map_add,hPphysical,hh,hdatum,
    chartGradientMap_classical_datum E (A.chart_contDiff a) (A.chart_symm_contDiff a)
      f0 (hf0.of_le (by simp)) hyE,hs hyE]
  exact sub_add_cancel _ _

end WeightedCalderon.CriticalRegularity
