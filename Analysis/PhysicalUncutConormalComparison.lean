module
public import PhysicalUncutPlaneComparison
public import PhysicalCanonicalSymbolRegularity

/-! The genuine ALL-frequency uncut plane response agrees with the constructed
transport response on the entire exterior-frequency open set. Both are actual
canonical weak solves; the equality follows from the ENTIRE physical boundary
datum and actual physical conormal uniqueness. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physical_uncut_component_conormal_eq_cut_trial
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α β : ℝ}
    (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (hUE' : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (χ : ContDiffBump (0:X n)) (ζ : X n → ℂ) (η : ContDiffBump (0:ℝ))
    (M : ℕ) (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) L)
    (Z : PhysicalPoissonComponent D A hA hUE' E
      (physicalParametricLayerTrial B E (frequencyCutoffAmplitude χ ζ) η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M 1) L)
    (ν : X n) (hν : χ.rOut≤‖ν‖) (y : X n)
    (hy : signedLayerCoordinates (y,(0:ℝ))∈E.source) :
    physicalFamilyConormalTrace D A E (fun q : X n × X (n+1) => W.solution q.1 q.2) (ν,y)=
      physicalFamilyConormalTrace D A E (fun q : X n × X (n+1) => Z.solution q.1 q.2) (ν,y) := by
  have hBoundary : ∀ x∈frontier (D.carrier : Set (X (n+1))),
      physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (ν,x)=
        physicalParametricLayerTrial B E (frequencyCutoffAmplitude χ ζ) η
          (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M 1 (ν,x) := by
    intro x hx
    rw [←physicalSimplePlaneLift_frequency_cutoff_zero E χ ζ η ν hν x]
    exact physicalSimplePlaneLift_frontier_eq_trial D.carrier D.carrier.isOpen
      E hSide B (frequencyCutoffAmplitude χ ζ) η M 1 ν hx
  have hFlux := physicalPoissonComponent_same_frontier_conormal D A hA hUE hUE' E
    _ _ L W Z ν hBoundary
  have hSideInv : ∀ x∈E.symm.source,
      x∈(D.carrier : Set (X (n+1))) ↔ 0<E.symm x 0 := by
    intro x hx
    simpa only [E.right_inv hx] using hSide (E.symm x) (E.map_target hx)
  have hFront := inverse_chart_face_mem_frontier (D.carrier : Set (X (n+1))) E.symm 0
    hSideInv (signedLayerCoordinates (y,0)) ⟨hy,signedLayerCoordinates_height (y,0)⟩
  exact hFlux hFront

end WeightedCalderon.GreenSource
