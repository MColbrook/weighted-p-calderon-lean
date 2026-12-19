module
public import BoundaryLiftCutoffProduct
public import PhysicalSchwartzTraceIdentification
public import PhysicalBoundaryFormChartQuantization
public import PhysicalBoundaryFormLocalization

/-! Genuine localization transfer for the SAME physical Schwartz input.
A real cutoff equal to one on the true boundary in the actual chart fixes
both actual input traces and every actual output test trace. Hence the
comparison form plus the cutoff difference has exactly the original form's
quantization on that chart. No pointwise interpretation of rough data.
Codex AI; actual native trace and cutoff product proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalBoundaryCutoff_compact_trace_eq_self_of_frontier_product
    (D : SmoothBoundedDomain (n+1))
    (θ φ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (h : ∀ x∈frontier (D.carrier : Set (Space (n+1))),
      θ.toFun x*φ.toFun x=φ.toFun x) :
    physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))=
      physicalFractionalTraceTwo D (compactBoundaryLift D φ) := by
  rw [physicalBoundaryCutoff_fractional_lift_product]
  apply physical_compact_fractionalTrace_eq_of_eqOn_frontier D
  intro x hx
  exact h x hx

theorem physicalBoundaryCutoff_schwartz_reading_eq_self
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (θ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hθ : ∀ x∈frontier (D.carrier : Set (Space (n+1)))∩E.target,θ.toFun x=1)
    (f : 𝓢(X n,ℂ)) (L : ℂ →L[ℝ] ℝ)
    (U : H¹((D.carrier : Set (Space (n+1)))))
    (hU : (wkpBaseCoordinateCLM U : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => L (physicalCompactSchwartzBoundaryLift E ζ η f x)) :
    physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport
      (physicalFractionalTraceTwo D U)=physicalFractionalTraceTwo D U := by
  obtain ⟨hS,hC⟩ := physicalCompactSchwartzBoundaryLift_smooth_compact
    E hEi ζ hζ hζc η hTube f
  let φ : 𝓓((⊤ : Opens (X (n+1))),ℂ) :=
    ⟨physicalCompactSchwartzBoundaryLift E ζ η f,hS,hC,subset_univ _⟩
  have hTrace := physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    D φ φ L U hU (fun _ _ => rfl)
  rw [hTrace]
  apply physicalBoundaryCutoff_compact_trace_eq_self_of_frontier_product D
  intro x hx
  change θ.toFun x*L (physicalCompactSchwartzBoundaryLift E ζ η f x)=
    L (physicalCompactSchwartzBoundaryLift E ζ η f x)
  by_cases ht : x∈E.target
  · rw [hθ x ⟨hx,ht⟩,one_mul]
  · rw [physicalCompactSchwartzBoundaryLift_zero_off_target E ζ η f x ht,map_zero,mul_zero]

theorem physical_comparison_localized_form_apply_of_fixed
    (D : SmoothBoundedDomain (n+1))
    (M T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (θ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (F G : BoundaryData D 2)
    (hF : physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport F=F)
    (hG : physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport G=G) :
    (M+physicalBoundaryLocalizeForm D θ (T-M)) F G=T F G := by
  change M F G+(T-M)
    (physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport F)
    (physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport G)=T F G
  rw [hF,hG]
  change M F G+(T F G-M F G)=T F G
  ring

theorem physical_form_chart_quantization_of_localized_difference
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (j : Fin B.N) (hSource : (B.chart j).source=E.target)
    (θ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hθ : ∀ x∈frontier (D.carrier : Set (Space (n+1)))∩E.target,θ.toFun x=1)
    (M T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (ρ0 : X n → ℝ) (s : X n → X n → ℂ)
    (hQ : PhysicalFormLocalChartQuantization D
      (M+physicalBoundaryLocalizeForm D θ (T-M)) E ζ η B j ρ0 s) :
    PhysicalFormLocalChartQuantization D T E ζ η B j ρ0 s := by
  unfold PhysicalFormLocalChartQuantization at hQ ⊢
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hQ f
  have hFr := physicalBoundaryCutoff_schwartz_reading_eq_self
    D E hEi ζ hζ hζc η hTube θ hθ f Complex.reCLM Ur hUr
  have hFi := physicalBoundaryCutoff_schwartz_reading_eq_self
    D E hEi ζ hζ hζc η hTube θ hθ f Complex.imCLM Ui hUi
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro ρ hρ hρc hρV hρone
  obtain ⟨χ,hχS,hχ,hEq⟩ := hOutput ρ hρ hρc hρV hρone
  have hG : physicalBoundaryCutoff D θ.toFun θ.contDiff θ.hasCompactSupport
      (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
      physicalFractionalTraceTwo D (compactBoundaryLift D χ) := by
    apply physicalBoundaryCutoff_compact_trace_eq_self_of_frontier_product D
    intro x hx
    by_cases hz : χ.toFun x=0
    · rw [hz,mul_zero]
    · have ht : x∈E.target := hSource ▸ hχS (subset_tsupport χ.toFun hz)
      rw [hθ x ⟨hx,ht⟩,one_mul]
  have hR := physical_comparison_localized_form_apply_of_fixed D M T θ
    (physicalFractionalTraceTwo D Ur)
    (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) hFr hG
  have hI := physical_comparison_localized_form_apply_of_fixed D M T θ
    (physicalFractionalTraceTwo D Ui)
    (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) hFi hG
  refine ⟨χ,hχS,hχ,?_⟩
  exact ((congrArg₂ (fun u v : ℝ => (u:ℂ)+Complex.I*(v:ℂ)) hR hI).symm).trans hEq

end WeightedCalderon.GreenSource
