module
public import ActualCompactPhysicalPoissonComponent
public import MatrixPhysicalBoundaryForm

/-! Actual weak DN of ANY genuine H1 lift with the same scalar values as the
constructed compact Poisson lifting equals the TRUE physical conormal pairing.
The full native graph equality follows from base-coordinate injectivity; no
trace or conormal equality certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Distributions Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalPoissonComponent_DN_readout_of_H1_same_value
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (τ : X n × X (n+1) → ℂ) (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E τ L)
    (ν : X n) (P : H¹((D.carrier : Set (Space (n+1)))))
    (hP : (wkpBaseCoordinateCLM P : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => L (τ (ν,x)))
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) :
    letI := D.geometricAtlas
    Integrable (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux A (W.solution ν).toFun) x)
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
      (physicalFractionalTraceTwo D P)
      (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
        ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux A (W.solution ν).toFun) x
          ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  have hEq : P=compactBoundaryLift D (W.lifting ν) := by
    apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
    apply Lp.ext
    exact hP.trans ((compactBoundaryLift_base_ae D (W.lifting ν)).trans
      (Filter.Eventually.of_forall (fun x => W.lifting_eq ν x))).symm
  rw [hEq]
  exact matrixPhysicalBoundaryForm_actual_classical_conormal D A hA hUE
    (W.lifting ν) (W.solution ν) (W.canonical ν) (W.harmonic ν) χ

end WeightedCalderon.GreenSource
