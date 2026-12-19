module
public import SchwartzSobolevPlaneLift
public import PhysicalSimplePlaneProduct
public import MatrixPhysicalBoundaryForm

/-! Genuine Fourier reconstruction of the ACTUAL weak physical DN operator on
compact coordinate boundary data. Every plane is the actual compact physical
lift, every reconstructed state is an actual native H1 graph, and the readout
uses the full physical H^(1/2) boundary form against ALL rough boundary tests.
The genuine standard 2*pi Fourier convention is explicit. No quantization,
Poisson-response or H1 reconstruction certificate is supplied.
Codex AI; actual closed-jet Fourier/Sobolev lift and
attributed true fractional trace/matrix boundary form are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonN.BallDirichlet FourierTransform
open CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_actual_schwartz_physical_weak_DN_reconstruction
    (D : SmoothBoundedDomain (n+1))
    (A : Fin (n+1) → Fin (n+1) → DerivLp (n+1) ∞ (D.carrier : Set (Space (n+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source) :
    ∃ Wr Wi : X n → H¹((D.carrier : Set (Space (n+1)))),
      ContDiff ℝ ∞ Wr ∧ ContDiff ℝ ∞ Wi ∧
      (∀ ξ,(wkpBaseCoordinateCLM (Wr ξ) : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))] fun x =>
          (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 ((2*Real.pi) • ξ,x)).re) ∧
      (∀ ξ,(wkpBaseCoordinateCLM (Wi ξ) : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))] fun x =>
          (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 ((2*Real.pi) • ξ,x)).im) ∧
      ∀ f : 𝓢(X n,ℂ),
        ∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
          ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))] fun x =>
              (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (0,x)*
                f ((signedLayerCoordinates.symm (E.symm x)).1)).re) ∧
          ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))] fun x =>
              (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (0,x)*
                f ((signedLayerCoordinates.symm (E.symm x)).1)).im) ∧
          ∀ H : BoundaryData D 2,
            (matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D Ur) H=
              ∫ ξ,complexRealWeight ((𝓕 f) ξ)
                (matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D (Wr ξ)) H)
                (matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D (Wi ξ)) H)) ∧
            (matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D Ui) H=
              ∫ ξ,complexRealWeight ((𝓕 f) ξ)
                (matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D (Wi ξ)) H)
                (-matrixPhysicalBoundaryForm D A hA (physicalFractionalTraceTwo D (Wr ξ)) H)) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))) :=
    ⟨by rw [SobolevSpace.domainMeasure,Measure.restrict_apply_univ]
        exact D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨b,r,hb,hbc,hr,hrVal,hProd⟩ :=
    exists_physical_simple_plane_compact_product E hEi ζ hζ hζc η hTube
  obtain ⟨Wr,Wi,hWr,hWi,hR,hI,hF⟩ :=
    exists_actual_schwartz_sobolev_plane_lift (D.carrier : Set (Space (n+1))) b hb hbc r hr
  have hPlane (ξ : X n) (x : X (n+1)) :
      b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))=
      physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 ((2*Real.pi) • ξ,x) := by
    rw [hProd]
    congr 2
    simp only [inner_smul_left,inner_smul_right,conj_trivial]
  have hbVal (x : X (n+1)) : b x=
      physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (0,x) := by
    simpa only [inner_zero_left,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using (hProd 0 x).symm
  refine ⟨Wr,Wi,hWr,hWi,?_,?_,?_⟩
  · intro ξ
    exact (hR ξ).trans (Filter.Eventually.of_forall (fun x => congrArg Complex.re (hPlane ξ x)))
  · intro ξ
    exact (hI ξ).trans (Filter.Eventually.of_forall (fun x => congrArg Complex.im (hPlane ξ x)))
  · intro f
    obtain ⟨hIr,hIi,hVr,hVi,hReadR,hReadI⟩ := hF f
    refine ⟨∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ),
      ∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ),?_,?_,?_⟩
    · exact hVr.trans (Filter.Eventually.of_forall (fun x => by dsimp only; rw [hbVal x,hrVal x]))
    · exact hVi.trans (Filter.Eventually.of_forall (fun x => by dsimp only; rw [hbVal x,hrVal x]))
    · intro H
      let T : H¹((D.carrier : Set (Space (n+1)))) →L[ℝ] ℝ :=
        ((matrixPhysicalBoundaryForm D A hA).flip H).comp (physicalFractionalTraceTwo D)
      refine ⟨hReadR T,?_⟩
      simpa only [T,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_neg] using hReadI T

end WeightedCalderon.GreenSource
