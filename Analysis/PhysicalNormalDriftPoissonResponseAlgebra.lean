module
public import ActualCanonicalPhysicalPlaneResponse
public import PhysicalMatrixDriftTrialConormalExpansion

/-! Literal true physical Poisson response = actual compact trial response
minus its constructed correction. This uses ordinary derivative linearity and
the genuine intrinsic conormal; it is not an assumed response identity.
Codex AI; actual physical normal/metric algebra reused. -/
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

theorem physicalPairSolutionConormal_matrix_eq_trial_sub
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (τ : X n × X (n+1) → ℂ) (hτ : ∀ ν,ContDiff ℝ ∞ (fun x => τ (ν,x)))
    (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM)
    {q : X n × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    physicalPairSolutionConormal D A E Wr.solution Wi.solution q=
      physicalComplexCorrectionConormal D A E
        (fun ν x => (τ (ν,x)).re) (fun ν x => (τ (ν,x)).im) q-
          physicalComplexCorrectionConormal D A E Wr.correction Wi.correction q := by
  have hr : (fun z : X n × X (n+1) => Wr.solution z.1 z.2)=
      (fun z => (τ z).re-Wr.correction z.1 z.2) :=
    funext (fun z => Wr.solution_eq z.1 z.2)
  have hi : (fun z : X n × X (n+1) => Wi.solution z.1 z.2)=
      (fun z => (τ z).im-Wi.correction z.1 z.2) :=
    funext (fun z => Wi.solution_eq z.1 z.2)
  have hRe := physicalFamilyConormalTrace_matrix_sub D A hA E hE hEi hG hN hSide
    (fun z => (τ z).re) (fun z => Wr.correction z.1 z.2)
    (fun ν => Complex.reCLM.contDiff.comp (hτ ν)) (fun ν => (Wr.correction_smooth ν).1) hq
  have hIm := physicalFamilyConormalTrace_matrix_sub D A hA E hE hEi hG hN hSide
    (fun z => (τ z).im) (fun z => Wi.correction z.1 z.2)
    (fun ν => Complex.imCLM.contDiff.comp (hτ ν)) (fun ν => (Wi.correction_smooth ν).1) hq
  unfold physicalPairSolutionConormal physicalComplexCorrectionConormal realImagPair
  rw [hr,hi,hRe,hIm]
  push_cast
  ring

end WeightedCalderon.GreenSource
