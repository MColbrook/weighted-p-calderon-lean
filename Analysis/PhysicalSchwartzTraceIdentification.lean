module
public import SchwartzPhysicalH1Representative
public import PhysicalLayerFractionalTrace
public import PhysicalChartSchwartzLift

/-! Actual common physical fractional traces for the Poisson/Schwartz
and chart-kernel constructions. Pointwise equality is derived from the
true boundary side and the actual coordinate face; equality of native
H1 data uses weak-coordinate uniqueness and genuine trace injectivity.
No desired operator or trace certificate is assumed in the application.
Codex AI; attributed native trace and genuine normal-face results reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physical_schwartz_lift_eq_chart_lift_on_frontier
    (D : SmoothBoundedDomain (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (i : Fin B.N) (hSource : (B.chart i).source=E.target)
    (hParam : ∀ y : X n,@chartBoundaryParametrization n
      (D.carrier : Set (Space (n+1))) B i y=E (signedLayerCoordinates (y,(0:ℝ))))
    (hV : @chartBoundaryParameterDomain n
      (D.carrier : Set (Space (n+1))) B i =
        {y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (σ : X n → ℝ) (η : ContDiffBump (0:ℝ)) (f : 𝓢(X n,ℂ))
    (G : X (n+1) → ℂ) (hGS : tsupport G⊆(B.chart i).source)
    (hGFace : ∀ y∈@chartBoundaryParameterDomain n
      (D.carrier : Set (Space (n+1))) B i,
      G (@chartBoundaryParametrization n (D.carrier : Set (Space (n+1))) B i y)=
        (σ y:ℂ)*f y) :
    EqOn (physicalCompactSchwartzBoundaryLift E (fun y => (σ y:ℂ)) η f)
      G (frontier (D.carrier : Set (Space (n+1)))) := by
  intro x hx
  by_cases hxt : x∈E.target
  · obtain ⟨y,hy,hey⟩ := physical_normal_chart_frontier_is_face
      (D.carrier : Set (Space (n+1))) D.carrier.isOpen E hSide x ⟨hxt,hx⟩
    have hgy := hGFace y (by rw [hV]; exact hy)
    rw [hParam] at hgy
    rw [←hey,physicalCompactSchwartzBoundaryLift_on_face E _ η f y hy]
    exact hgy.symm
  · rw [physicalCompactSchwartzBoundaryLift_zero_off_target E _ η f x hxt]
    exact (image_eq_zero_of_notMem_tsupport (fun h =>
      hxt (hSource ▸ hGS h))).symm

theorem physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    (D : SmoothBoundedDomain (n+1))
    (φ ψ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℂ))
    (L : ℂ →L[ℝ] ℝ) (U : H¹((D.carrier : Set (Space (n+1)))))
    (hU : (wkpBaseCoordinateCLM U : Space (n+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
        fun x => L (φ x))
    (hFront : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (n+1))))) :
    physicalFractionalTraceTwo D U =
      physicalFractionalTraceTwo D
        (compactBoundaryLift D (physicalComplexTrialComponent ψ L)) := by
  have hNative : U=compactBoundaryLift D (physicalComplexTrialComponent φ L) := by
    apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
    filter_upwards [hU,compactBoundaryLift_base_ae D
      (physicalComplexTrialComponent φ L)] with x hu hp
    exact hu.trans hp.symm
  rw [hNative]
  apply physical_compact_fractionalTrace_eq_of_eqOn_frontier D
  intro x hx
  exact congrArg L (hFront hx)

end WeightedCalderon.GreenSource
