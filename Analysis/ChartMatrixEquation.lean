module

public import ChartMatrixFlux
public import ChartMatrixPairing
public import ChartVectorLoadExtensions

/-! Constructed actual measurable-matrix weak equation in a genuine chart.
Both target coefficient matrix and L2 vector load are constructed by true
Lp pullback/zero extension. The physical all-H10 matrix-gradient equation,
actual general H1 component chain rule, exact Piola matrix identity and
true cutoff-test row support prove the literal target matrix variational
equation. No autonomous nonlinear curved equation, global extension PDE,
coefficient differentiability, transported gradient/PDE certificate or
energy estimate is supplied. The later source wrapper constructs these
physical native coefficients and the localized H1 component from the
original gamma weak state. Reuse attributed actual Piola/native proofs
through imports; new assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_chart_matrix_vector_divergence_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω)
    (f : Fin n → DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v=
        -(∑ i : Fin n,⟪f i,derivCoordCLM i v⟫_ℝ))
    (χ ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun ⊆ (A.chart a).target)
    (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => ξ.toFun y*wkpBaseCoordinateCLM U ((A.chart a).symm y))
    (hcore : ∀ y ∈ tsupport χ.toFun,ξ.toFun =ᶠ[nhds y] 1) :
    ∃ (C : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n))
      (F : Fin n → DerivLp n 2 (HalfSpace.upper n)),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
        C i j y=physicalPiolaMatrix (A.chart a) B y i j) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
        F i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j : Fin n => f j x)) y) i) ∧
      ∀ v : H10SpaceOn n (HalfSpace.upper n),
        interiorVariableCoeffForm (multiplicationCoefficientOperator C) Z
          (cutoffH10 (HalfSpace.isOpen_upper n) χ v)=
            -(∑ i : Fin n,⟪F i,derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ) := by
  let q := actualMatrixFlux B U
  have hqweak : ∀ v : H10SpaceOn n Ω,
      (∑ i : Fin n,⟪q i,derivCoordCLM i v⟫_ℝ)=-(∑ i : Fin n,⟪f i,derivCoordCLM i v⟫_ℝ) := by
    intro v
    rw [actualMatrixFlux_pairing_eq_form]
    exact hweak v
  have hξ : ∀ y ∈ tsupport χ.toFun,ξ.toFun y=1 :=
    fun y hy => (hcore y hy).eq_of_nhds
  obtain ⟨Q,F,hQ,hF,hEquation⟩ :=
    exists_actual_chart_vector_divergence_extensions A a he hei q f hqweak χ ξ hχ hξ
  obtain ⟨C,hC⟩ := exists_actual_chartMatrix_extension A a B
  have hmatrix := actual_chart_matrixFlux_representation_on_core A a B U ξ Z hZ
    (tsupport χ.toFun) hχ hcore C Q hC hQ
  refine ⟨C,F,hC,hF,?_⟩
  intro v
  rw [← actual_chart_matrixFlux_pairing_eq_of_on_cutoff (HalfSpace.isOpen_upper n) C Z Q χ hmatrix v]
  exact hEquation v

end WeightedCalderon.CriticalRegularity
