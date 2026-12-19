module
public import SchwartzPhysicalBoundaryLift

/-! Actual native H1 representatives of the genuine compact physical Schwartz
lift, constructed directly from its proved global smoothness and support.
This fixes the same input state before all output tests. No Fourier/readout
certificate is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Distributions Sobolev ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_physical_schwartz_H1_representatives
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (f : 𝓢(X n,ℂ)) :
    ∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
      ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
      ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) := by
  let F := physicalCompactSchwartzBoundaryLift E ζ η f
  obtain ⟨hF,hFc⟩ := physicalCompactSchwartzBoundaryLift_smooth_compact
    E hEi ζ hζ hζc η hTube f
  have hr : ContDiff ℝ ∞ (fun x => (F x).re) := Complex.reCLM.contDiff.comp hF
  have hi : ContDiff ℝ ∞ (fun x => (F x).im) := Complex.imCLM.contDiff.comp hF
  have hrc : HasCompactSupport (fun x => (F x).re) :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport F) hFc _
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx];rfl)
  have hic : HasCompactSupport (fun x => (F x).im) :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport F) hFc _
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx];rfl)
  let R : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ) :=
    ⟨fun x => (F x).re,hr,hrc,subset_univ _⟩
  let I : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ) :=
    ⟨fun x => (F x).im,hi,hic,subset_univ _⟩
  exact ⟨compactBoundaryLift D R,compactBoundaryLift D I,
    compactBoundaryLift_base_ae D R,compactBoundaryLift_base_ae D I⟩

end WeightedCalderon.GreenSource
