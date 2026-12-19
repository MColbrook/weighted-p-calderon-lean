module
public import ChartMatrixEquation
public import ChartH1PhysicalGradient
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.LocalizedZeroTrace
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates
/-! The original zero-trace state gives an actual zero-trace chart state.
The original matrix weak equation constructs its Piola matrix and load;
arbitrary native tests supported in a genuine plateau inherit the local PDE.
The inverse chart reconstructs the SAME physical weak gradient on that plateau.
Attributed PDEAtlas pullback/Piola and actual chart matrix proofs are reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_H10_chart_state_and_local_matrix_equation
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : H10SpaceOn n Ω)
    (f : Fin n → DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      variableCoeffForm (multiplicationCoefficientOperator B) U v=
        -(∑ i : Fin n,⟪f i,derivCoordCLM i v⟫_ℝ))
    (χ ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun ⊆ (A.chart a).target)
    (hξ : tsupport ξ.toFun ⊆ (A.chart a).target)
    (hcore : ∀ y ∈ tsupport χ.toFun,ξ.toFun =ᶠ[nhds y] 1)
    (W : Set (EuclideanSpace ℝ (Fin n))) (hχone : ∀ y∈W,χ.toFun y=1) :
    ∃ (Z : H10SpaceOn n (HalfSpace.upper n))
      (C : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
      (F : Fin n → DerivLp n 2 (HalfSpace.upper n)),
      Z=localizedHalfSpacePullbackCLM A.isOpen.measurableSet
        (A.chart_contDiff a) (A.chart_symm_contDiff a)
        (A.chart_target_bounded a) (A.chart_mem_iff_upper a) ξ hξ U ∧
      ((wkpBaseCoordinateCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y => ξ.toFun y*wkpBaseCoordinateCLM
            (U : WkpSpaceOn n 1 2 Ω) ((A.chart a).symm y)) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈W →
        chartGradientMap (A.chart a) y
          (wkpGradientCLM (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y)=
          WithLp.toLp 2 (fun j => derivCoordCLM j U ((A.chart a).symm y))) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
        C i j y=physicalPiolaMatrix (A.chart a) B y i j) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
        F i y=(piolaTransform (A.chart a)
          (fun x => WithLp.toLp 2 (fun j : Fin n => f j x)) y) i) ∧
      ∀ v : H10SpaceOn n (HalfSpace.upper n),
        (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∉W →
          wkpBaseCoordinateCLM
            (v : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y=0) →
        variableCoeffForm (multiplicationCoefficientOperator C) Z v=
          -(∑ i : Fin n,⟪F i,derivCoordCLM i v⟫_ℝ) := by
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
  obtain ⟨C,F,hC,hF,hEquation⟩ :=
    exists_actual_chart_matrix_vector_divergence_equation A a he hei B
      (U : WkpSpaceOn n 1 2 Ω) f hweak χ ξ hχ
      (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) hbase hcore
  have hWsupport : W ⊆ tsupport χ.toFun := by
    intro y hy
    exact subset_tsupport χ.toFun (by change χ.toFun y≠0; rw [hχone y hy]; norm_num)
  have hcoreW : ∀ y∈W,ξ.toFun =ᶠ[nhds y] 1 :=
    fun y hy => hcore y (hWsupport hy)
  have hgradient := actual_chartGradientMap_H1_component_ae_on_core A a ξ
    (U : WkpSpaceOn n 1 2 Ω)
    (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) hbase hcoreW
  refine ⟨Z,C,F,rfl,hbase,?_,hC,hF,?_⟩
  · filter_upwards [hgradient] with y hy hyW
    exact hy (hχ (hWsupport hyW)) hyW
  · intro v hv
    have hfix : cutoffH10 (HalfSpace.isOpen_upper n) χ v=v := by
      apply cutoffH10_eq_self_of_base_ae
      filter_upwards [hv] with y hy
      change χ.toFun y*wkpBaseCoordinateCLM
        (v : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y=
          wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y
      by_cases hyW : y∈W
      · rw [hχone y hyW,one_mul]
      · rw [hy hyW,mul_zero]
    have hh := hEquation v
    rw [hfix] at hh
    exact hh

end WeightedCalderon.CriticalRegularity
