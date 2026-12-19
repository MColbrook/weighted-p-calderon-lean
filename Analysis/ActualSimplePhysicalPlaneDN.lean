module
public import PhysicalSimplePlaneDNReadout
public import PhysicalPoissonComponent
public import SmoothMatrixDNConormalReadout

/-! The actual bounded-size plane lift has the SAME entire physical datum as
the constructed transport trial. True weak uniqueness consequently identifies
its canonical solution and the actual weak physical DN form with that SAME
physical conormal response. No DN readout or quantization certificate is input.
Codex AI; true chart face and Gauss--Green proofs reused. -/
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

theorem exists_actual_simple_plane_DN_readouts
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0:ℝ)) (M : ℕ) (h : ℝ)
    (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E
      (physicalParametricLayerTrial B E a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h) L)
    (hEi : ContDiffOn ℝ ∞ E.symm E.target)
    (ha : ContDiff ℝ ∞ a)
    {K : Set (X n)} (hK : IsCompact K) (ha0 : ∀ ν y,y∉K → a (ν,y)=0)
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source) :
    ∃ φ : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ),
      (∀ ν x,φ ν x=L (physicalSimplePlaneLift E a η h (ν,x))) ∧
      ∀ (ν : X n) (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)),

    letI := D.geometricAtlas
    MeasureTheory.Integrable (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux A (W.solution ν).toFun) x)
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
      (physicalFractionalTraceTwo D (compactBoundaryLift D (φ ν)))
      (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
        ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux A (W.solution ν).toFun) x
          ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  obtain ⟨hSimple,hPhysicalK,hSupport⟩ := physicalSimplePlaneLift_joint_smooth_and_support
    E hEi a ha hK ha0 η hTube h
  let T := E '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut))
  let f := fun q : X n × X (n+1) => L (physicalSimplePlaneLift E a η h q)
  have hf : ContDiff ℝ ∞ f := L.contDiff.comp hSimple
  have hSupp : ∀ ν x,x∉T → f (ν,x)=0 := by
    intro ν x hx
    have hz := image_eq_zero_of_notMem_tsupport (fun hm => hx (hSupport ν hm))
    exact (congrArg L hz).trans L.map_zero
  let φ := compactParametricBoundaryTest f hf T hPhysicalK hSupp
  refine ⟨φ,fun ν x => rfl,?_⟩
  intro ν χ
  exact physicalSimplePlaneLift_actual_DN_readout D A hA hUE E hSide B a η M h L W φ
    (fun ν x => rfl) ν χ

end WeightedCalderon.GreenSource
