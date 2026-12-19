module
public import PhysicalUncutConormalComparison

/-! Exact high-frequency equality of the genuine ALL-frequency uncut physical
DN plane symbol and the actual transported comparison symbol. The standard
joint functions use physical normalized conormal; BOTH real components and
the full physical face are retained. Codex AI. -/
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

theorem physical_uncut_DN_plane_symbol_eq_cut_trial_on_exterior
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
    (M : ℕ)
    (Wr : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.imCLM)
    (Zr : PhysicalPoissonComponent D A hA hUE' E
      (physicalParametricLayerTrial B E (frequencyCutoffAmplitude χ ζ) η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M 1) Complex.reCLM)
    (Zi : PhysicalPoissonComponent D A hA hUE' E
      (physicalParametricLayerTrial B E (frequencyCutoffAmplitude χ ζ) η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M 1) Complex.imCLM) :
    EqOn (Function.uncurry (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution))
      (Function.uncurry (physicalCanonicalDNPlaneSymbol D A E Zr.solution Zi.solution))
      ({y | signedLayerCoordinates (y,(0:ℝ))∈E.source} ×ˢ {ξ | χ.rOut≤‖ξ‖}) := by
  intro q hq
  have hr := physical_uncut_component_conormal_eq_cut_trial D A hA hUE hUE' E hSide
    B χ ζ η M Complex.reCLM Wr Zr q.2 hq.2 q.1 hq.1
  have hi := physical_uncut_component_conormal_eq_cut_trial D A hA hUE hUE' E hSide
    B χ ζ η M Complex.imCLM Wi Zi q.2 hq.2 q.1 hq.1
  change physicalPlaneDephase 1 (q.2,q.1)*
      ((physicalFamilyConormalTrace D A E (fun z : X n × X (n+1) => Wr.solution z.1 z.2) (q.2,q.1):ℂ)+
        Complex.I*(physicalFamilyConormalTrace D A E (fun z : X n × X (n+1) => Wi.solution z.1 z.2) (q.2,q.1):ℂ))=_
  rw [hr,hi]
  rfl

end WeightedCalderon.GreenSource
