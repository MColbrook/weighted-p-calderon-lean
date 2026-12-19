module
public import ChartMatrixEquation
public import ActualLocalChartFluxTransport
import Mathlib.Tactic
/-! Actual scalar-source matrix Piola equation; native load/test and matrix flux identities reused. No source derivative or transported equation certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Boundary
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_chart_matrix_scalar_equation
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (B : Fin n→Fin n→DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω)
    (f0 : DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x∉(A.chart a).source → baseCoordCLM v x=0) →
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v=
        ⟪f0,baseCoordCLM v⟫_ℝ)
    (χ ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun⊆(A.chart a).target)
    (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n)→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => ξ.toFun y*wkpBaseCoordinateCLM U ((A.chart a).symm y))
    (hcore : ∀ y∈tsupport χ.toFun,ξ.toFun =ᶠ[nhds y] 1) :
    ∃ (C : Fin n→Fin n→DerivLp n ∞ (HalfSpace.upper n))
      (F : DerivLp n 2 (HalfSpace.upper n)),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(A.chart a).target → ∀ i j,
        C i j y=physicalPiolaMatrix (A.chart a) B y i j) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y∈(A.chart a).target →
        F y=|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
          f0 ((A.chart a).symm y)) ∧
      ∀ v : H10SpaceOn n (HalfSpace.upper n),
        interiorVariableCoeffForm (multiplicationCoefficientOperator C) Z
          (cutoffH10 (HalfSpace.isOpen_upper n) χ v)=
          ⟪F,baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ := by
  let q := actualMatrixFlux B U
  have hqweak : ∀ v : H10SpaceOn n Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x∉(A.chart a).source → baseCoordCLM v x=0) →
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪f0,baseCoordCLM v⟫_ℝ := by
    intro v hv
    rw [actualMatrixFlux_pairing_eq_form]
    exact hweak v hv
  obtain ⟨Q,hQ⟩ := exists_actual_chartFlux_extension A a he hei ξ q
  obtain ⟨_Cf,_hCf,hLoad⟩ := exists_chartLoad_extension A a
  obtain ⟨F,_hFnorm,hF⟩ := hLoad f0
  have hQχ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      y∈tsupport χ.toFun → ∀ i,
        Q i y=(piolaTransform (A.chart a)
          (fun x => WithLp.toLp 2 (fun j => q j x)) y) i := by
    filter_upwards [hQ] with y hy hys
    exact hy (hχ hys) ((hcore y hys).eq_of_nhds)
  have hFχ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      y∈tsupport χ.toFun →
        F y=|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *
          f0 ((A.chart a).symm y) := by
    filter_upwards [hF] with y hy hys
    exact hy (hχ hys)
  obtain ⟨C,hC⟩ := exists_actual_chartMatrix_extension A a B
  have hMatrix := actual_chart_matrixFlux_representation_on_core A a B U ξ Z hZ
    (tsupport χ.toFun) hχ hcore C Q hC hQχ
  refine ⟨C,F,hC,hF,?_⟩
  intro v
  rw [←actual_chart_matrixFlux_pairing_eq_of_on_cutoff
    (HalfSpace.isOpen_upper n) C Z Q χ hMatrix v]
  exact actual_local_weakFlux_chartPullback_cutoff_identity
    A a q f0 hqweak χ hχ Q F hQχ hFχ v
end WeightedCalderon.CriticalRegularity
