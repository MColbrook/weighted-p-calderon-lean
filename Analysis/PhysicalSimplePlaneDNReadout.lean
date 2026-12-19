module
public import PhysicalSimplePlaneLift
public import PhysicalPoissonComponent
public import SmoothMatrixDNConormalReadout

/-! The actual bounded-size plane lift has the SAME entire physical datum as
the constructed transport trial. True weak uniqueness consequently identifies
its canonical solution and the actual weak physical DN form with that SAME
physical conormal response. No DN readout or quantization certificate is input.
Codex AI; true chart face and Gauss--Green proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalSimplePlaneLift_frontier_eq_trial
    (Ω : Set (X (n+1))) (hΩ : IsOpen Ω)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈Ω ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0:ℝ)) (M : ℕ) (h : ℝ) (ν : X n) :
    EqOn (fun x => physicalSimplePlaneLift E a η h (ν,x))
      (fun x => physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)) (frontier Ω) := by
  intro x hx
  change physicalSimplePlaneLift E a η h (ν,x)=physicalParametricLayerTrial B E a η
    (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x)
  by_cases hxT : x∈E.target
  · obtain ⟨y,hy,hyx⟩ := physical_normal_chart_frontier_is_face Ω hΩ E hSide x ⟨hxT,hx⟩
    rw [←hyx,physicalParametricLayerTrial_on_face B E a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)) _ M h ν hy]
    unfold physicalSimplePlaneLift
    rw [physicalChartZeroExtension_on_chart E _ hy]
    simp only [nativeSimplePlaneLift,signedLayerCoordinates.symm_apply_apply,
      η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le),Complex.ofReal_one,one_mul]
  · simp [physicalSimplePlaneLift,physicalParametricLayerTrial,physicalChartZeroExtension,hxT]

theorem physicalSimplePlaneLift_actual_canonical_state
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0:ℝ)) (M : ℕ) (h : ℝ)
    (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E
      (physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h) L)
    (φ : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (hφ : ∀ ν x,φ ν x=L (physicalSimplePlaneLift E a η h (ν,x)))
    (ν : X n) : compactBoundaryLift D (W.solution ν)=
      matrixBoundaryDirichletState D A hA hUE (φ ν) := by
  have hBoundary : EqOn (W.lifting ν).toFun (φ ν).toFun (frontier (D.carrier : Set (X (n+1)))) := by
    intro x hx
    change W.lifting ν x=φ ν x
    rw [W.lifting_eq ν x,hφ ν x]
    exact congrArg L ((physicalSimplePlaneLift_frontier_eq_trial
      (D.carrier : Set (X (n+1))) D.carrier.isOpen E hSide B a η M h ν hx).symm)
  exact (W.canonical ν).trans
    (matrixBoundaryDirichletState_eq_of_boundary_values_any_ellipticity_witness D A hA hUE hUE
      (W.lifting ν) (φ ν) hBoundary)

theorem physicalSimplePlaneLift_actual_DN_readout
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0:ℝ)) (M : ℕ) (h : ℝ)
    (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E
      (physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h) L)
    (φ : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (hφ : ∀ ν x,φ ν x=L (physicalSimplePlaneLift E a η h (ν,x)))
    (ν : X n) (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) :
    letI := D.geometricAtlas
    MeasureTheory.Integrable (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux A (W.solution ν).toFun) x)
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
      (physicalFractionalTraceTwo D (compactBoundaryLift D (φ ν)))
      (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
        ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux A (W.solution ν).toFun) x
          ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  exact matrixPhysicalBoundaryForm_actual_classical_conormal D A hA hUE (φ ν) (W.solution ν)
    (physicalSimplePlaneLift_actual_canonical_state D A hA hUE E hSide B a η M h L W φ hφ ν)
    (W.harmonic ν) χ

end WeightedCalderon.GreenSource
