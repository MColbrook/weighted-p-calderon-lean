module
public import FullPaperPhysicalChartQuantizationSourceBridge
/-! Actual quantization is invariant under equality on the FULL H1/2 carrier.
The classical Schwartz inputs and output tests belong to that carrier by the
genuine compact smooth lift theorem; no equality outside the carrier is used. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon WeightedCalderon.GreenSource
open scoped ContDiff ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem formLocalChartQuantization_congr_on_H12 {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (B C : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hEq : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → B f g=C f g)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hEi : ContDiff ℝ ∞ E.symm) (zeta : Space m → ℂ)
    (hzeta : ContDiff ℝ ∞ zeta) (hzetac : HasCompactSupport zeta)
    (eta : ContDiffBump (0 : ℝ))
    (hTube : tsupport zeta ×ˢ Set.Icc (-eta.rOut) eta.rOut ⊆
      firstNormalEmbedding ⁻¹' E.source)
    (A : SmoothBoundaryAtlas D) (i : Fin A.N) (rho0 : Space m → ℝ)
    (s : Space m → Space m → ℂ)
    (hB : FormLocalChartQuantization D B E zeta eta A i rho0 s) :
    FormLocalChartQuantization D C E zeta eta A i rho0 s := by
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hB f
  obtain ⟨hLift,hLiftC⟩ :=
    compactSchwartzBoundaryLift_smooth_compact E hEi zeta hzeta hzetac eta hTube f
  let Phi : TestFunction (⊤ : TopologicalSpace.Opens (Space (m+1))) ℂ (⊤ : ℕ∞) :=
    ⟨compactSchwartzBoundaryLift E zeta eta f,hLift,hLiftC,subset_univ _⟩
  let phiR := physicalComplexTrialComponent Phi Complex.reCLM
  let phiI := physicalComplexTrialComponent Phi Complex.imCLM
  have hr : MemBoundaryH12 D
      (fun P => (compactSchwartzBoundaryLift E zeta eta f P.val).re) :=
    compact_ambient_memBoundaryH12 D phiR
  have hi : MemBoundaryH12 D
      (fun P => (compactSchwartzBoundaryLift E zeta eta f P.val).im) :=
    compact_ambient_memBoundaryH12 D phiI
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro rho hrho hrhoc hSupp hOne
  obtain ⟨chi,hChi,hFace,hEquation⟩ := hOutput rho hrho hrhoc hSupp hOne
  refine ⟨chi,hChi,hFace,?_⟩
  rw [←hEq _ _ hr (compact_ambient_memBoundaryH12 D chi),
    ←hEq _ _ hi (compact_ambient_memBoundaryH12 D chi)]
  exact hEquation

end PalomarPaper
end
