module
public import ActualLocalNativeChartH2
public import ActualSmoothCenteredChartFlux
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
/-! The constructed H2 chart graph is the SAME actual localized H1 pullback.
On a true cutoff-one core its genuine centered nonlinear flux equals the
physical Piola flux almost everywhere. All changes of variables are proved
quasi-measure-preserving; native Lp values are read only by actual AE identities.
PDEAtlas Apache-2.0 and attributed shifted chart gradient proofs reused.
Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.Extension PDE.Elliptic.Regularity.Quasilinear
open PDE.Analysis.Operator
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem actual_native_chart_H2_lower_eq_localized_pullback {n : ℕ} [Fact (0<n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (u : Wkp0SpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM u ((hΩ.chart a).symm y)) :
    lowerOrderCLM (by omega : 1≤2) W =
      (localizedHalfSpacePullbackCLM hΩ.isOpen.measurableSet
        (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
        (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) η hη u :
          WkpSpaceOn n 1 2 (HalfSpace.upper n)) := by
  apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper n)
  apply Lp.ext
  have hP := localizedHalfSpacePullbackCLM_base_ae hΩ.isOpen.measurableSet
    (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
    (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) η hη u
  filter_upwards [hW,hP,ae_restrict_mem (HalfSpace.isOpen_upper n).measurableSet]
    with y hWy hPy hy
  change W.val (baseIndex n 2) y=_
  rw [hWy]
  change _=baseCoordCLM
    (localizedHalfSpacePullbackCLM hΩ.isOpen.measurableSet
      (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
      (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) η hη u) y
  rw [hPy]
  by_cases hηy : η.toFun y=0
  · simp only [hηy,zero_mul]
  · have hyt : y ∈ (hΩ.chart a).target := hη
      (subset_tsupport η.toFun hηy)
    have hyΩ : (hΩ.chart a).symm y ∈ Ω :=
      (hΩ.chart_mem_iff_upper a _ ((hΩ.chart a).map_target hyt)).mpr (by
        rw [(hΩ.chart a).right_inv hyt]
        exact hy)
    rw [indicator_of_mem hyΩ]

theorem actual_native_chart_H2_centered_flux_eq_physical_Piola_on_core
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (u : Wkp0SpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM u ((hΩ.chart a).symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : Fin n → DerivLp n 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u x)+g x)-J (g x)=
        WithLp.toLp 2 (fun i => q i x))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hCore : ∀ y ∈ S,η.toFun =ᶠ[𝓝 y] 1) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ S →
      actualCenteredChartFlux (hΩ.chart a) J g
        (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y) =
      piolaTransform (hΩ.chart a) (fun x => WithLp.toLp 2 (fun i => q i x)) y := by
  let P := localizedHalfSpacePullbackCLM hΩ.isOpen.measurableSet
    (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
    (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) η hη u
  have hLower := actual_native_chart_H2_lower_eq_localized_pullback hΩ a η hη u W hW
  have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        Lp.euclideanTuple (fun i => derivCoordCLM i P) := by
    rw [hLower]
    filter_upwards [wkpGradientCLM_apply_ae (P : WkpSpaceOn n 1 2 (HalfSpace.upper n)),
      Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i P)] with y hG hTuple
    exact PiLp.ext fun i => (hG i).trans (hTuple i).symm
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hSource : E.source ⊆ Ω := fun _ hx => hx.2
  have hLocal : ∀ᵐ y ∂domainMeasure n E.target,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i u (E.symm y))+g (E.symm y))-J (g (E.symm y))=
        WithLp.toLp 2 (fun i => q i (E.symm y)) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (hΩ.chart_symm_contDiff a) (hΩ.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hSource hq)
  have hLocalImp := (ae_restrict_iff' E.open_target.measurableSet).mp hLocal
  have hGradient := chartGradientMap_localizedPullback_ae_on_core hΩ.isOpen.measurableSet
    (hΩ.chart a) (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
    (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) η hη u hCore
  filter_upwards [hGrad,hGradient,ae_restrict_of_ae hLocalImp,
    ae_restrict_mem (HalfSpace.isOpen_upper n).measurableSet] with y hGy hMap hqy hy hs
  have hηy : η.toFun y=1 := (hCore y hs).eq_of_nhds
  have hyη : y ∈ tsupport η.toFun := subset_tsupport η.toFun (by change η.toFun y ≠ 0; rw [hηy]; norm_num)
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hη hyη,hy⟩
  rw [hGy]
  simp only [actualCenteredChartFlux,chartFlux,pullbackFlux,chartGradientMap,
    ContinuousLinearMap.adjoint_adjoint,inverseChartJacobianWeight]
  have hMapY := hMap hs
  simp only [chartGradientMap] at hMapY
  rw [hMapY]
  exact congrArg (fun z => |(fderiv ℝ (fun w => (hΩ.chart a).symm w) y).det| •
    fderiv ℝ (fun w => hΩ.chart a w) ((hΩ.chart a).symm y) z) (hqy hyE)

end WeightedCalderon.CriticalRegularity
