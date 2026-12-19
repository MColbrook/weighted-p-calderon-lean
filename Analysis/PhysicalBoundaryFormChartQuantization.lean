module
public import PhysicalWeakDNChartQuantization

/-! Exact local chart quantization of an actual bounded physical boundary
form. This ordinary predicate is used ONLY as a constructed conclusion:
the SAME actual Schwartz input is chosen before all output tests, and the
literal physical surface Jacobian and 2*pi normalization remain visible.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN
open WeightedCalderon.WeakProblem SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def PhysicalFormLocalChartQuantization
    (D : SmoothBoundedDomain (n+1))
    (T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ζ : X n → ℂ) (η : ℝ → ℝ)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (i : Fin B.N) (ρ0 : X n → ℝ) (s : X n → X n → ℂ) : Prop :=
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  ∀ f : 𝓢(X n,ℂ),∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
    ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
    ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) ∧
    ∀ ρ : X n → ℝ,ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      tsupport ρ⊆chartBoundaryParameterDomain (Ω := D.carrier) i →
      (∀ y∈tsupport ρ,ρ0 y=1) →
      ∃ χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ),
        tsupport χ.toFun⊆(B.chart i).source ∧
        (∀ y∈chartBoundaryParameterDomain (Ω := D.carrier) i,
          χ (chartBoundaryParametrization i y)=ρ y) ∧
        ((T (physicalFractionalTraceTwo D Ur)
          (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ):ℂ)+
          Complex.I*(T (physicalFractionalTraceTwo D Ui)
            (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ)=
          ∫ y : X n,((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
            physicalSymbolQuantization s f y

end WeightedCalderon.GreenSource
