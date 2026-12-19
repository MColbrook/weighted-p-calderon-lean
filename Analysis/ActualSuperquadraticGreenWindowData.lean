module
public import ActualSuperquadraticCompactGreenWindows
/-! Concrete data of a CONSTRUCTED superquadratic compact Green window.
The source is the exact full-energy H01 map of the stored actual G; it is not a
replaceable inverse field. The record retains real compact accessible source
geometry, genuine on-test readout compatibility, native model and actual Green
window. The following factory constructs it from the original data, so this
record is never an unproved final inverse or geometry certificate premise.
Codex AI; all stored analytic properties are conclusions
of the attributed actual compact coupled-source/Green construction. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open WeightedCalderon.ExteriorHilbert WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

structure SuperquadraticCompactGreenWindow
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X))
    (T : Set X) (g : CalderonN.MetricField (m+1)) (K : Set X) where
  sourceRoom : Opens X
  compactSource : IsCompact (closure (sourceRoom : Set X))
  accessibleSource : closure (sourceRoom : Set X)⊆exteriorAccessible D.carrier a
  sourceInside : (sourceRoom : Set X)⊆T
  sourceInDomain : (sourceRoom : Set X)⊆Dhat.carrier
  gluing : (partialDirichletH1 O (frontier (Dhat.carrier : Set X))×
    (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule)→L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set X)
  exterior : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X))
    (gluing (u,z))=u.val
  reading :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    ∀ (Q : Opens X) (hQD : (Q : Set X)⊆D.carrier)
      (hQW : (Q : Set X)⊆sourceRoom)
      (J : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule→L[ℝ]
        HkSpaceOn (m+1) 1 (Q : Set X)),
      (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set X) Q.isOpen φ) →
      ∀ u z,restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (gluing (u,z))=
        physicalRegularInteriorPairReadout D O Q (frontier (Dhat.carrier : Set X)) hQD
          (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule J (u,z)
  model : CalderonN.MetricField (m+1)
  smoothModel : CalderonN.SmoothMetric univ model
  modelMatches : EqOn model g (sourceRoom : Set X)
  ellipticity : ℝ
  nativeElliptic : AEUniformlyElliptic
    (w1MatrixBase (globalSmoothTensorGraph Dhat (CalderonN.divergenceCoeff model)
      (smoothMetric_divergenceCoeff_global model smoothModel) 1)) ellipticity
  nativeWindow : ActualMatchedKernelWindow D Dhat (CalderonN.divergenceCoeff model)
    (smoothMetric_divergenceCoeff_global model smoothModel) nativeElliptic
    (exteriorEnlargedH10Source Dhat O hΓO bE hB
      (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule
      (actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O
        (frontier (Dhat.carrier : Set X))) gluing exterior) (sourceRoom : Set X)
  covers : (frontier (D.carrier : Set X)∪K)⊆nativeWindow.room
  green : CalderonN.GreenGerm (nativeWindow.room : Set X) g
    (actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff model)
      (smoothMetric_divergenceCoeff_global model smoothModel) nativeElliptic nativeWindow.residual)

end WeightedCalderon.PhysicalExterior
