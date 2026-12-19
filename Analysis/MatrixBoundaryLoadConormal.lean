module
public import C1SmoothMatrixFlux
public import FiniteOrderSupportedGaussGreen
public import MatrixBoundaryLiftWeak

/-! True conormal reading of an actual native smooth-matrix load against
an H10 column. The C2 ambient representative is finite-order data already
constructed for genuine kernel columns. Its classical homogeneous equation
is DERIVED from the actual compact-test native equation. Actual supported
Gauss--Green then identifies the load integral with the physical outward
normal flux and actual surface measure. No classical PDE or conormal
reading is supplied as a certificate. New assembly by Codex AI
Codex AI, reusing attributed native matrix, density,
weak-coordinate uniqueness and PDEAtlas Gauss--Green proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem native_H10_classical_column_divergence
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (U : H¹₀((D.carrier : Set (Space (m+1)))))
    (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hUg : (wkpBaseCoordinateCLM U.val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g)
    (hweak : ∀ ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))),
      tsupport ψ.1.toFun ⊆ V →
      interiorVariableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) U.val (testFunctionToH10 ψ)=0) :
    ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,
      PDE.divergence (classicalSmoothMatrixFlux G g) x=0 := by
  apply classical_C1_divergence_eq_zero_of_inner_tests _ (D.carrier.isOpen.inter hV)
    _ (classicalSmoothMatrixFlux_contDiff_one G hG g hg)
  intro σ
  let ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))) :=
    ⟨σ.1,fun x hx => (σ.2 hx).1⟩
  have hψV : tsupport ψ.1.toFun ⊆ V := fun x hx => (σ.2 hx).2
  have hb : (wkpBaseCoordinateCLM (testFunctionToH10 ψ).val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] ψ.1.toFun :=
    baseCoordCLM_testFunction_apply_ae ψ
  have he := (nativeH1MatrixEnergy_classical_representatives D G hG U.val
    (testFunctionToH10 ψ).val g ψ.1.toFun (hg.of_le (by norm_num))
      (ψ.1.contDiff.of_le (by simp)) hUg hb).2
  have hz : (∫ x,⟪classicalSmoothMatrixFlux G g x,gradient σ.1.toFun x⟫_ℝ
      ∂domainMeasure D.carrier)=0 := by
    rw [← he,nativeH1MatrixEnergy_H10_right]
    exact hweak ψ hψV
  have hfull (E : Set (Space (m+1))) (hE : tsupport σ.1.toFun ⊆ E) :
      (∫ x in E,⟪classicalSmoothMatrixFlux G g x,gradient σ.1.toFun x⟫_ℝ)=
        ∫ x,⟪classicalSmoothMatrixFlux G g x,gradient σ.1.toFun x⟫_ℝ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero : gradient σ.1.toFun x=0 := by
      rw [gradient,fderiv_of_notMem_tsupport ℝ (fun hs => hx (hE hs)),map_zero]
    rw [hzero,inner_zero_right]
  exact (hfull _ σ.2).trans ((hfull _ (fun x hx => (σ.2 hx).1)).symm.trans hz)

 theorem matrixBoundaryLoad_eq_actual_conormal
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (U : H¹₀((D.carrier : Set (Space (m+1)))))
    (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hUg : (wkpBaseCoordinateCLM U.val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g)
    (hweak : ∀ ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))),
      tsupport ψ.1.toFun ⊆ V →
      interiorVariableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) U.val (testFunctionToH10 ψ)=0)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    letI := D.geometricAtlas
    Integrable (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x)
      (domainMeasure D.carrier) ∧
    Integrable (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux G g) x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    (∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x
      ∂domainMeasure D.carrier)=
      ∫ x,φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux G g) x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ
  have hload : loadFunctional F U=∫ x,F x*g x ∂domainMeasure D.carrier := by
    rw [loadFunctional_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hUg] with x hx
    simp only [Real.inner_apply]
    change F x*baseCoordCLM U x=F x*g x
    rw [show baseCoordCLM U x=g x from hx]
  have hprod : Integrable (fun x => F x*g x) (domainMeasure D.carrier) := by
    apply (L2.integrable_inner (𝕜 := ℝ) F (baseCoordCLM U)).congr
    filter_upwards [hUg] with x hx
    simp only [Real.inner_apply]
    change F x*baseCoordCLM U x=F x*g x
    rw [show baseCoordCLM U x=g x from hx]
  have he := (nativeH1MatrixEnergy_classical_representatives D G hG
    (compactBoundaryLift D φ) U.val φ.toFun g (φ.contDiff.of_le (by simp))
      (hg.of_le (by norm_num)) (compactBoundaryLift_base_ae D φ) hUg).2
  have heq : (∫ x,F x*g x ∂domainMeasure D.carrier)=
      ∫ x,⟪classicalSmoothMatrixFlux G g x,gradient φ.toFun x⟫_ℝ ∂domainMeasure D.carrier := by
    calc
      _ = loadFunctional F U := hload.symm
      _ = interiorVariableCoeffForm (multiplicationCoefficientOperator A) (compactBoundaryLift D φ) U :=
        (native_matrix_boundary_lift_weak D G hG φ U).symm
      _ = nativeH1MatrixEnergy A (compactBoundaryLift D φ) U.val :=
        (nativeH1MatrixEnergy_H10_right A _ U).symm
      _ = ∫ x,⟪classicalSmoothMatrixFlux G φ.toFun x,gradient g x⟫_ℝ ∂domainMeasure D.carrier := he
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall
        (fun x => classicalSmoothMatrixFlux_pairing_symmetric G hG φ.toFun g x))
  have hgg := supported_C1_gaussGreen D V (classicalSmoothMatrixFlux G g)
    (classicalSmoothMatrixFlux_contDiff_one G hG g hg) φ.toFun φ.contDiff φ.hasCompactSupport hφ
    (native_H10_classical_column_divergence D G hG V hV U g hg hUg hweak)
  exact ⟨hprod,hgg.2.1,heq.trans hgg.2.2⟩

end WeightedCalderon.GreenSource
