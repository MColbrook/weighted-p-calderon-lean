module
public import ExteriorActualBoundaryFormReduction
public import ExteriorInnerLifting
public import ActualSuperquadraticDataForm

/-! ACTUAL superquadratic physical DATA equality yields equal exterior
readouts for the constructed common-coercive full-pair source. The
interior spaces and boundary lifts are the literal canonical weighted
gradient closures/tensor lifts selected from the original continuous
physical backgrounds. The inner map is the genuine exterior H^(1/2) trace.
No minimized-energy identity, alternative boundary form, or source
equality certificate is assumed. The physical exterior matrix form and
the geometric domain are realized separately and will be composed here.
This is a variational exterior-state equality, not yet a Green kernel or
physical isometry theorem. Codex AI; accepted
actual source bounds, physical DATA and Hilbert proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.ExteriorHilbert
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

def actualSuperquadraticInteriorSpace
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :=
  let b := actualContinuousSourceBounds D p γ a hγ ha
  WeightedCompletion.weightedGradientClosure b.upper hp b.upper_nonneg γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp

instance actualSuperquadraticInteriorSpace_complete
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    CompleteSpace (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule :=
  (actualSuperquadraticInteriorSpace D hp γ a hγ ha).isClosed.completeSpace_coe

def actualSuperquadraticBoundaryLift
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    BoundaryData D 2 →L[ℝ]
      Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier) :=
  let b := actualContinuousSourceBounds D p γ a hγ ha
  superquadraticPhysicalTensorLift D hp b.upper b.radius b.upper_nonneg b.radius_pos.le γ a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp b.field_upper_ae

theorem actualSuperquadraticDataForm_eq_projected
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    actualSuperquadraticDataForm D hp γ a hγ ha =
      HilbertBoundary.projectedBoundaryForm (actualSuperquadraticInteriorSpace D hp γ a hγ ha)
        (actualSuperquadraticBoundaryLift D hp γ a hγ ha) := by
  unfold actualSuperquadraticDataForm superquadraticPhysicalBoundaryForm
    actualSuperquadraticInteriorSpace actualSuperquadraticBoundaryLift
  rfl

def actualSuperquadraticExteriorInteriorLift
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) :
    partialDirichletH1 O S →L[ℝ]
      Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier) :=
  (actualSuperquadraticBoundaryLift D hp γ a hγ ha).comp (exteriorInnerTrace D O S)

theorem actual_superquadratic_data_exterior_source_eq
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hData : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁ =
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1)))
    (B : partialDirichletH1 O S →L[ℝ] partialDirichletH1 O S →L[ℝ] ℝ)
    (hB : IsCoercive B) (ell : StrongDual ℝ (partialDirichletH1 O S)) :
    (coerciveExtendedSource (X := partialDirichletH1 O S) B
      (actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
      (actualSuperquadraticExteriorInteriorLift D hp γ₁ a₁ hγ₁ ha₁ O S) hB ell).1 =
    (coerciveExtendedSource (X := partialDirichletH1 O S) B
      (actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
      (actualSuperquadraticExteriorInteriorLift D hp γ₂ a₂ hγ₂ ha₂ O S) hB ell).1 := by
  have hForms :
      HilbertBoundary.projectedBoundaryForm
        (actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
        (actualSuperquadraticBoundaryLift D hp γ₁ a₁ hγ₁ ha₁) =
      HilbertBoundary.projectedBoundaryForm
        (actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
        (actualSuperquadraticBoundaryLift D hp γ₂ a₂ hγ₂ ha₂) := by
    rw [← actualSuperquadraticDataForm_eq_projected,← actualSuperquadraticDataForm_eq_projected]
    exact hData
  have h := coerciveExtendedSource_exterior_eq_of_boundaryForm_eq
    (X := partialDirichletH1 O S) (Z := BoundaryData D 2) B (exteriorInnerTrace D O S)
    (actualSuperquadraticInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
    (actualSuperquadraticBoundaryLift D hp γ₁ a₁ hγ₁ ha₁)
    (actualSuperquadraticInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
    (actualSuperquadraticBoundaryLift D hp γ₂ a₂ hγ₂ ha₂) hB hForms
  exact congrArg (fun Q : StrongDual ℝ (partialDirichletH1 O S) →L[ℝ] partialDirichletH1 O S => Q ell) h

end WeightedCalderon.PhysicalExterior
