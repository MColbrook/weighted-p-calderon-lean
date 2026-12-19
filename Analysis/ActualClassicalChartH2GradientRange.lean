module
public import ActualNativeChartH2FluxIdentification
public import NativeFirstFieldGradientIdentity
/-! Actual ambient C1 physical values identify the SAME native chart H2 base
and weak gradient with the literal classical cutoff pullback. Quasi-measure-
preserving transport is used only on the true chart target, with cutoff-zero
cases handled explicitly. A compact attained joint position/gradient range
is then constructed, rather than supplied. No derivative trace is assumed.
PDEAtlas Apache-2.0 and Mathlib change of variables/weak uniqueness reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem exists_actual_classical_chart_H2_value_gradient_and_compact_range
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (η χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hχ : tsupport χ.toFun ⊆ (hΩ.chart a).target)
    (u : Wkp0SpaceOn n 1 2 Ω) (W : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (hW : (W.val (baseIndex n 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => η.toFun y*baseCoordCLM u ((hΩ.chart a).symm y))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v)
    (hu : (baseCoordCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] v) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      w=(fun y => η.toFun y*v ((hΩ.chart a).symm y)) ∧
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) :
          EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] w) ∧
      ((wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n (HalfSpace.upper n)] gradient w) ∧
      IsCompact K ∧ K ⊆ (hΩ.chart a).target ×ˢ Set.univ ∧
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →
        (y,wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) y) ∈ K := by
  let w (y : EuclideanSpace ℝ (Fin n)) := η.toFun y*v ((hΩ.chart a).symm y)
  have hw : ContDiff ℝ 1 w :=
    (η.contDiff.of_le (by simp)).mul (hv.comp (hΩ.chart_symm_contDiff a))
  have hwc : HasCompactSupport w := η.hasCompactSupport.mul_right
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hSource : E.source ⊆ Ω := fun _ hx => hx.2
  have hLocal : (fun y => baseCoordCLM u (E.symm y)) =ᵐ[domainMeasure n E.target]
      fun y => v (E.symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (hΩ.chart_symm_contDiff a) (hΩ.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hSource hu)
  have hLocalImp := (ae_restrict_iff' E.open_target.measurableSet).mp hLocal
  have hBase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (HalfSpace.upper n)] w := by
    filter_upwards [hW,ae_restrict_of_ae hLocalImp,
      ae_restrict_mem (HalfSpace.isOpen_upper n).measurableSet] with y hWy huy hy
    change W.val (baseIndex n 2) y=w y
    rw [hWy]
    by_cases hηy : η.toFun y=0
    · simp only [w,hηy,zero_mul]
    · have hyT : y ∈ (hΩ.chart a).target := hη (subset_tsupport η.toFun hηy)
      have hyE : y ∈ E.target := by
        rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
        exact ⟨hyT,hy⟩
      exact congrArg (fun z : ℝ => η.toFun y*z) (huy hyE)
  have hRows := ae_all_iff.mpr fun i =>
    wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper n)
      (lowerOrderCLM (by omega : 1≤2) W) hw.contDiffOn hBase i
  have hGradient : (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n (HalfSpace.upper n)] gradient w := by
    filter_upwards [hRows,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) W)]
      with y hy hg
    exact PiLp.ext fun i => (hg i).trans ((hy i).trans (PDE.gradient_apply_eq_partialDeriv w y i).symm)
  have hGradientCont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hw.continuous_fderiv (by norm_num))
  let K := (fun y => (y,gradient w y)) '' tsupport χ.toFun
  have hK : IsCompact K := χ.hasCompactSupport.image (continuous_id.prodMk hGradientCont)
  refine ⟨w,K,rfl,hw,hwc,hBase,hGradient,hK,?_,?_⟩
  · rintro yz ⟨y,hy,rfl⟩
    exact ⟨hχ hy,mem_univ _⟩
  · filter_upwards [hGradient] with y hy
    intro hyχ
    exact ⟨y,hyχ,by rw [hy]⟩

end WeightedCalderon.CriticalRegularity
