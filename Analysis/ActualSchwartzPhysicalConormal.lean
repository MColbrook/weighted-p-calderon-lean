module
public import SchwartzPhysicalBoundaryLift
public import PhysicalPoissonH1Readout

/-! Literal ALL-frequency Schwartz reconstruction of the genuine physical DN
response by the conormals of the actual uncut compact-plane Poisson solves.
The H1 graph identities are proved and the physical Gauss--Green readout is
applied, not assumed. The 2*pi convention and true surface measure remain
explicit. Frequency/surface Fubini and pointwise quantization are separate.
Codex AI; attributed true native solve, trace and
bounded Fourier/Sobolev calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPatch CalderonPatch.BoundaryLayer FourierTransform
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Distributions Sobolev ENNReal SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

def physicalSolutionConormalBoundaryPairing
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1))
    (ψ χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) : ℝ :=
  letI := D.geometricAtlas
  ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
    (classicalSmoothMatrixFlux A ψ.toFun) x
    ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier

theorem actual_uncut_physical_DN_Schwartz_conormal_reconstruction
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (Wr : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.imCLM) :
    ∀ f : 𝓢(X n,ℂ),∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
      ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
      ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) ∧
      ∀ χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ),
        (matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
          (physicalFractionalTraceTwo D Ur) (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
          ∫ ξ,complexRealWeight ((𝓕 f) ξ)
            (physicalSolutionConormalBoundaryPairing D A (Wr.solution ((2*Real.pi) • ξ)) χ)
            (physicalSolutionConormalBoundaryPairing D A (Wi.solution ((2*Real.pi) • ξ)) χ)) ∧
        (matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
          (physicalFractionalTraceTwo D Ui) (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
          ∫ ξ,complexRealWeight ((𝓕 f) ξ)
            (physicalSolutionConormalBoundaryPairing D A (Wi.solution ((2*Real.pi) • ξ)) χ)
            (-physicalSolutionConormalBoundaryPairing D A (Wr.solution ((2*Real.pi) • ξ)) χ)) := by
  obtain ⟨Pr,Pi,hPr,hPi,hPrVal,hPiVal,hF⟩ :=
    exists_actual_schwartz_physical_weak_DN_reconstruction D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE E hEi ζ hζ hζc η hTube
  have hrRead (ξ : X n) (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) :
      matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
        (physicalFractionalTraceTwo D (Pr ξ)) (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
          physicalSolutionConormalBoundaryPairing D A (Wr.solution ((2*Real.pi) • ξ)) χ :=
    (physicalPoissonComponent_DN_readout_of_H1_same_value D A hA hUE E _ Complex.reCLM
      Wr ((2*Real.pi) • ξ) (Pr ξ) (hPrVal ξ) χ).2
  have hiRead (ξ : X n) (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) :
      matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
        (physicalFractionalTraceTwo D (Pi ξ)) (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
          physicalSolutionConormalBoundaryPairing D A (Wi.solution ((2*Real.pi) • ξ)) χ :=
    (physicalPoissonComponent_DN_readout_of_H1_same_value D A hA hUE E _ Complex.imCLM
      Wi ((2*Real.pi) • ξ) (Pi ξ) (hPiVal ξ) χ).2
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hRead⟩ := hF f
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro χ
  obtain ⟨hR,hI⟩ := hRead (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
  refine ⟨hR.trans ?_,hI.trans ?_⟩
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by dsimp only; rw [hrRead ξ χ,hiRead ξ χ])
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by dsimp only; rw [hrRead ξ χ,hiRead ξ χ])

end WeightedCalderon.GreenSource
