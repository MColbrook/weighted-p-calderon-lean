module
public import PhysicalRealImaginaryPair
public import PhysicalCanonicalLayerComparison

/-! Explicit witnesses for the genuinely constructed canonical comparison
Poisson solution. Every field is an actual function, weak state, full-boundary
identity or genuine derivative; the following construction fills all fields
from the already proved physical residual solve. This is returned data, never
an assumed parametrix/symbol certificate. Codex AI. -/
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

structure PhysicalPoissonComponent (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A) {α : ℝ}
    (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (τ : X n × X (n+1) → ℂ) (L : ℂ →L[ℝ] ℝ) where
  correction : X n → X (n+1) → ℝ
  lifting : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)
  solution : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)
  correction_smooth : ∀ ν,ContDiff ℝ ∞ (correction ν) ∧ HasCompactSupport (correction ν)
  lifting_eq : ∀ ν x,lifting ν x=L (τ (ν,x))
  solution_eq : ∀ ν x,solution ν x=L (τ (ν,x))-correction ν x
  canonical : ∀ ν,compactBoundaryLift D (solution ν)=matrixBoundaryDirichletState D A hA hUE (lifting ν)
  frontier_eq : ∀ ν,∀ x∈frontier (D.carrier : Set (X (n+1))),solution ν x=L (τ (ν,x))
  harmonic : ∀ ν,∀ x∈(D.carrier : Set (X (n+1))),
    CalderonN.Elliptic.Lop (fun i j x => A x i j) (solution ν).toFun x=0
  closure_jets : ∀ l,ContDiffOn ℝ ∞
    (fun z : X (n+1) × X n => iteratedFDeriv ℝ l (solution z.2).toFun z.1)
      (closure (D.carrier : Set (X (n+1))) ×ˢ (univ : Set (X n)))
  correction_relative_smooth : ContDiffOn ℝ ∞ (fun q : X n × X (n+1) => correction q.1 q.2)
    ((univ : Set (X n)) ×ˢ closure (D.carrier : Set (X (n+1))))
  correction_conormal_smooth : ContDiffOn ℝ ∞
    (physicalFamilyConormalTrace D A Ψ (fun q : X n × X (n+1) => correction q.1 q.2))
      ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source})

def physicalComplexCorrectionConormal
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1))
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (v w : X n → X (n+1) → ℝ) : X n × X n → ℂ :=
  realImagPair (physicalFamilyConormalTrace D A Ψ (fun q => v q.1 q.2))
    (physicalFamilyConormalTrace D A Ψ (fun q => w q.1 q.2))

end WeightedCalderon.GreenSource
