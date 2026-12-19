module
public import ActualH10ChartScalarState
public import ActualScalarChartMatrixEquation
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates
/-! The original scalar H10 law constructs the SAME genuine chart H10 state,
actual scalar Piola L2 load and all supported plateau equations, retaining
the base and physical-gradient readings. No derivative of the scalar source
or transported PDE/state certificate is supplied. 
Native localized zero-trace pullback and the genuine scalar Piola leaf reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_H10_chart_state_and_local_scalar_matrix_equation
    {n : ℕ} [Fact (0<n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : H10SpaceOn n Ω)
    (f0 : DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      variableCoeffForm (multiplicationCoefficientOperator B) U v=
        ⟪f0,baseCoordCLM v⟫_ℝ)
    (χ ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun⊆(A.chart a).target)
    (hξ : tsupport ξ.toFun⊆(A.chart a).target)
    (hcore : ∀ y∈tsupport χ.toFun,ξ.toFun =ᶠ[nhds y] 1)
    (W : Set (EuclideanSpace ℝ (Fin n))) (hχone : ∀ y∈W,χ.toFun y=1) :
    ∃ (Z : H10SpaceOn n (HalfSpace.upper n))
      (C : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
      (F : DerivLp n 2 (HalfSpace.upper n)),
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
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(A.chart a).target →∀ i j,
        C i j y=physicalPiolaMatrix (A.chart a) B y i j) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(A.chart a).target →
        F y=|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
          f0 ((A.chart a).symm y)) ∧
      ∀ v : H10SpaceOn n (HalfSpace.upper n),
        (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∉W →
          wkpBaseCoordinateCLM (v : WkpSpaceOn n 1 2 (HalfSpace.upper n)) y=0) →
        variableCoeffForm (multiplicationCoefficientOperator C) Z v=
          ⟪F,baseCoordCLM v⟫_ℝ := by
  classical
  have hWsupport : W⊆tsupport χ.toFun := by
    intro y hy
    exact subset_tsupport χ.toFun (by
      change χ.toFun y≠0
      rw [hχone y hy]
      norm_num)
  have hWtarget : W⊆(A.chart a).target := hWsupport.trans hχ
  have hcoreW : ∀ y∈W,ξ.toFun =ᶠ[nhds y] 1 :=
    fun y hy => hcore y (hWsupport hy)
  obtain ⟨Z,hZ,hbase,hgradient⟩ :=
    exists_actual_H10_chart_scalar_state_on_plateau A a U ξ hξ W hWtarget hcoreW
  obtain ⟨C,F,hC,hF,hEquation⟩ :=
    exists_actual_chart_matrix_scalar_equation A a he hei B
      (U : WkpSpaceOn n 1 2 Ω) f0 (fun v _ => hweak v)
      χ ξ hχ (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n)) hbase hcore
  refine ⟨Z,C,F,hZ,hbase,hgradient,hC,hF,?_⟩
  intro v hv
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
