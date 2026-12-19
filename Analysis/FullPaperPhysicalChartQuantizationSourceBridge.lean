module
public import FullPaperPhysicalChartQuantizationPrimitives
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperSobolevSourceBridge
/-! The genuine native operator quantization constructs its pure full formula.
The SAME actual H1 real/imaginary inputs are retained before every output test.
Classical frontier values equal their true fractional traces by actual smooth
compact trace identification; no trace/operator certificate is added to the
final theorem. Codex AI; attributed native chart, Schwartz trace and
full fractional boundary-form proofs are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon
open WeightedCalderon.GreenSource SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem formLocalChartQuantization_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (Q : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      StrongDual ℝ (WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ)))
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hEi : ContDiff ℝ ∞ E.symm) (zeta : Space m → ℂ)
    (hzeta : ContDiff ℝ ∞ zeta) (hzetac : HasCompactSupport zeta)
    (eta : ContDiffBump (0 : ℝ))
    (hTube : tsupport zeta ×ˢ Set.Icc (-eta.rOut) eta.rOut ⊆
      firstNormalEmbedding ⁻¹' E.source)
    (A : SmoothBoundaryAtlas D) (i : Fin A.N) (rho0 : Space m → ℝ)
    (s : Space m → Space m → ℂ)
    (hNative : PhysicalFormLocalChartQuantization (toSourceDomain D) Q E zeta eta
      (smoothBoundaryAtlasToNative D A) i rho0 s) :
    FormLocalChartQuantization D (boundaryH12FormOfNative D Q) E zeta eta A i rho0 s := by
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hNative f
  obtain ⟨hLift,hLiftCompact⟩ :=
    compactSchwartzBoundaryLift_smooth_compact E hEi zeta hzeta hzetac eta hTube f
  let Phi : TestFunction (⊤ : TopologicalSpace.Opens (Space (m+1))) ℂ (⊤ : ℕ∞) :=
    ⟨compactSchwartzBoundaryLift E zeta eta f,hLift,hLiftCompact,subset_univ _⟩
  let phiR := physicalComplexTrialComponent Phi Complex.reCLM
  let phiI := physicalComplexTrialComponent Phi Complex.imCLM
  have hUrRead : (wkpBaseCoordinateCLM Ur : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (fun x => Complex.reCLM (Phi x)) := by
    change (wkpBaseCoordinateCLM Ur : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (fun x => (compactSchwartzBoundaryLift E zeta eta f x).re)
    simpa only [compactSchwartzBoundaryLift_eq_native] using! hUr
  have hUiRead : (wkpBaseCoordinateCLM Ui : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (fun x => Complex.imCLM (Phi x)) := by
    change (wkpBaseCoordinateCLM Ui : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (fun x => (compactSchwartzBoundaryLift E zeta eta f x).im)
    simpa only [compactSchwartzBoundaryLift_eq_native] using! hUi
  have hrFrac := physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    (toSourceDomain D) Phi Phi Complex.reCLM Ur hUrRead (by intro x hx; rfl)
  have hiFrac := physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    (toSourceDomain D) Phi Phi Complex.imCLM Ui hUiRead (by intro x hx; rfl)
  have hdR : boundaryH12NativeDatum D
      (fun P => (compactSchwartzBoundaryLift E zeta eta f P.val).re) =
      WeakProblem.physicalFractionalTraceTwo (toSourceDomain D) Ur := by
    change boundaryH12NativeDatum D (fun P => phiR P.val) = _
    exact (compact_ambient_boundaryH12NativeDatum_eq D phiR).trans hrFrac.symm
  have hdI : boundaryH12NativeDatum D
      (fun P => (compactSchwartzBoundaryLift E zeta eta f P.val).im) =
      WeakProblem.physicalFractionalTraceTwo (toSourceDomain D) Ui := by
    change boundaryH12NativeDatum D (fun P => phiI P.val) = _
    exact (compact_ambient_boundaryH12NativeDatum_eq D phiI).trans hiFrac.symm
  refine ⟨ofNativeHk Ur,ofNativeHk Ui,?_,?_,?_⟩
  · simpa only [hkBase_eq_native,toNative_ofNative_Hk,
      compactSchwartzBoundaryLift_eq_native] using! hUr
  · simpa only [hkBase_eq_native,toNative_ofNative_Hk,
      compactSchwartzBoundaryLift_eq_native] using! hUi
  · intro rho hrho hrhoc hSupp hRhoOne
    have hSuppNative : tsupport rho ⊆
        @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1)))
          (smoothBoundaryAtlasToNative D A) i := by
      rwa [←boundaryChartParameterDomain_eq_native D A i]
    obtain ⟨chi,hChi,hFace,hEquation⟩ :=
      hOutput rho hrho hrhoc hSuppNative hRhoOne
    refine ⟨chi,hChi,?_,?_⟩
    · simpa only [boundaryChartParameterDomain_eq_native,
        boundaryChartParametrization_eq_native] using! hFace
    · unfold boundaryH12FormOfNative
      rw [hdR,hdI,compact_ambient_boundaryH12NativeDatum_eq D chi]
      simpa only [boundaryChartSurfaceJacobian_eq_native,
        symbolQuantization_eq_source] using! hEquation

end PalomarPaper
end
