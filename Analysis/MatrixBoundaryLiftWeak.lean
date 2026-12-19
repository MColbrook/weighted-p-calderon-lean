module
public import SmoothBoundaryLiftEquation
public import NativePositiveMatrixEnergy
public import LinearizedWeakForm

/-! The constructed smooth matrix boundary lift has its actual negative
conductivity divergence load against EVERY genuine native H10 test.
Actual coefficient rows and classical weak derivatives identify compact
test pairings; actual H10 density and continuity extend them. The lift
may cross the boundary and need not have zero trace. No all-test source
identity or Dirichlet solution is supplied as a certificate.
New proof assembly: Codex AI. Attributed real
native matrix-form, compact IBP, weak uniqueness and density proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem native_matrix_boundary_lift_weak
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (compactBoundaryLift D φ) v =
      loadFunctional (matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ) v := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let U := compactBoundaryLift D φ
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ
  have hAA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i j : Fin (m+1),A i j x=G x i j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact globalSmoothTensorGraph_base_ae D G hG 1 i j
  have hU : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ j : Fin (m+1),wkpCoordinateCLM (singleDerivIndex (m+1) j) U x=PDE.partialDeriv j φ.toFun x := by
    apply ae_all_iff.mpr
    intro j
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn D.carrier.isOpen U
      ((φ.contDiff.of_le (by simp)).contDiffOn) (compactBoundaryLift_base_ae D φ) j
  have heq : (fun w : H¹₀((D.carrier : Set (Space (m+1)))) =>
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U w) =
      (fun w : H¹₀((D.carrier : Set (Space (m+1)))) => loadFunctional F w) := by
    apply (denseRange_testFunctionToH10Linear (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).equalizer
      (by fun_prop) (by fun_prop)
    funext ψ
    let Z := testFunctionToH10 ψ
    have hZ : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        ∀ i : Fin (m+1),derivCoordCLM i Z x=PDE.partialDeriv i ψ.1.toFun x := by
      apply ae_all_iff.mpr
      intro i
      exact derivCoordCLM_testFunction_apply_ae i ψ
    have hb : (baseCoordCLM Z : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] ψ.1.toFun := by
      exact baseCoordCLM_testFunction_apply_ae ψ
    have hpt : (fun x => ∑ i : Fin (m+1),∑ j : Fin (m+1),
        A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*derivCoordCLM i Z x)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => ∑ i : Fin (m+1),matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x := by
      filter_upwards [hAA,hU,hZ] with x hAx hUx hZx
      apply Finset.sum_congr rfl
      intro i hi
      rw [matrixBoundaryFluxTest_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hAx i j,hUx j,hZx i]
    have hm := native_matrix_bilinear_integral A
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U) (fun i => derivCoordCLM i Z)
    have hload : loadFunctional F Z=∫ x,F x*ψ.1.toFun x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := by
      rw [loadFunctional_apply,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hb] with x hx
      simp only [Real.inner_apply,hx]
    calc
      _ = nativeMatrixBilinear A
          (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U) (fun i => derivCoordCLM i Z) := rfl
      _ = ∫ x,∑ i : Fin (m+1),∑ j : Fin (m+1),
          A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*derivCoordCLM i Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := hm.2
      _ = ∫ x,∑ i : Fin (m+1),matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := integral_congr_ae hpt
      _ = ∫ x,F x*ψ.1.toFun x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) :=
        matrixBoundaryForcing_tested (D.carrier : Set (Space (m+1))) G hG φ ψ
      _ = _ := hload.symm
  exact congrFun heq v

end WeightedCalderon.GreenSource
