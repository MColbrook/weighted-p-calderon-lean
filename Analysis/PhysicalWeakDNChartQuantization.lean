module
public import ActualPhysicalDNChartQuantization

/-! Genuine classical comparison-DN operator: actual Poisson solves and true
normal chart atlas are CONSTRUCTED before all Schwartz inputs/output tests.
The displayed ordinary predicate spells out the exact weak physical DN
quantization with its actual surface density. It is a CONCLUSION, never an
assumed analytic certificate. No nonlinear collar regularity is inferred.
Codex AI; attributed native, metric, area and Fourier
proofs reused throughout. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions Sobolev ENNReal SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def PhysicalWeakDNChartQuantization
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ζ : X n → ℂ) (η : ℝ → ℝ)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (j : Fin B.N) (s : X n → X n → ℂ) : Prop :=
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  ∀ f : 𝓢(X n,ℂ),∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
    ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
    ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) ∧
    ∀ ρ : X n → ℝ,ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      tsupport ρ⊆chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j →
      ∃ χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ),
        tsupport χ.toFun⊆(B.chart j).source ∧
        (∀ y∈chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
          χ.toFun (chartBoundaryParametrization (m := n) (Ω := D.carrier) j y)=ρ y) ∧
        ((matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
          (physicalFractionalTraceTwo D Ur)
          (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ):ℂ)+
          Complex.I*(matrixPhysicalBoundaryForm D
            (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
            (physicalFractionalTraceTwo D Ui)
            (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ)=
          ∫ y : X n,((ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y:ℝ):ℂ)*
            physicalSymbolQuantization s f y


end WeightedCalderon.GreenSource
