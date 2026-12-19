module
public import ActualSingularDataForm
public import ExteriorActualBoundaryFormReduction
public import ExteriorInnerLifting

/-! Concrete source-selected singular interior energy for exterior coupling.
The cutoff data are ACTUAL smooth compact functions, positive bands, genuine
AE support bounds, and value one on the entire physical frontier. Existence
is derived from the closure-continuous nonvanishing background; no boundary
operator or energy equality is assumed in the choice. The interior subspace
is the actual singular weighted-gradient closure, and the lift is literally
regularPhysicalTensorLift of that chosen genuine cutoff.
This source comparison is variational; no Green kernel, physical weak
interface gluing, metric isometry or global singular bound is claimed.
Codex AI; existing physical cutoff, singular DATA
and actual Hilbert projection proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.SingularSource WeightedCalderon.ExteriorHilbert
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable [Fact (0 < m+1)]

structure ActualSingularExteriorCutoff (D : SmoothBoundedDomain (m+1))
    (a : Space (m+1) → Space (m+1)) where
  lower : ℝ
  lower_pos : 0<lower
  cutoff : 𝓓((⊤ : Opens (Space (m+1))),ℝ)
  window : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,
    x∈tsupport cutoff.toFun → lower≤‖a x‖
  one_frontier : ∀ x∈frontier (D.carrier : Set (Space (m+1))),cutoff.toFun x=1

def actualSingularExteriorCutoff
    (D : SmoothBoundedDomain (m+1)) (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    ActualSingularExteriorCutoff D a :=
  Classical.choice (by
    obtain ⟨δ,V,hδ,hV,hΓV,hband,χ,hχV,hone,hwindow,hId⟩ :=
      exists_singular_full_boundary_regular_cutoff D a ha hne
    exact ⟨⟨δ,hδ,χ,hwindow,hone⟩⟩)

def actualSingularInteriorSpace
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    ClosedSubmodule ℝ
      (Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :=
  let b := actualContinuousSourceBounds D p γ a hγ ha
  SingularCompletion.weightedGradientClosure hp γ a
    b.weight_measurable b.field_measurable b.weight_nonneg

instance actualSingularInteriorSpace_complete
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    CompleteSpace (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule :=
  (actualSingularInteriorSpace D hp γ a hγ ha).isClosed.completeSpace_coe

def actualSingularBoundaryLift
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    BoundaryData D 2 →L[ℝ]
      Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier) :=
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let c := actualSingularExteriorCutoff D a ha hne
  regularPhysicalTensorLift D hp hp2 b.upper c.lower b.upper_nonneg c.lower_pos γ a
    b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
    c.cutoff.toFun c.cutoff.contDiff c.cutoff.hasCompactSupport

theorem actualSingularDataForm_eq_projected
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    actualSingularDataForm D hp hp2 γ a hγ ha hne =
      HilbertBoundary.projectedBoundaryForm (actualSingularInteriorSpace D hp γ a hγ ha)
        (actualSingularBoundaryLift D hp hp2 γ a hγ ha hne) := by
  let c := actualSingularExteriorCutoff D a ha hne
  have h := actualSingularDataForm_eq_regular D hp hp2 γ a hγ ha hne
    c.lower c.lower_pos c.cutoff c.window c.one_frontier
  exact h

def actualSingularExteriorInteriorLift
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) :
    partialDirichletH1 O S →L[ℝ]
      Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier) :=
  (actualSingularBoundaryLift D hp hp2 γ a hγ ha hne).comp (exteriorInnerTrace D O S)

theorem actual_singular_data_exterior_source_eq
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hData : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ =
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1)))
    (B : partialDirichletH1 O S →L[ℝ] partialDirichletH1 O S →L[ℝ] ℝ)
    (hB : IsCoercive B) (ell : StrongDual ℝ (partialDirichletH1 O S)) :
    (coerciveExtendedSource (X := partialDirichletH1 O S) B
      (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
      (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ O S) hB ell).1 =
    (coerciveExtendedSource (X := partialDirichletH1 O S) B
      (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
      (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ O S) hB ell).1 := by
  have hForms :
      HilbertBoundary.projectedBoundaryForm
        (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
        (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁) =
      HilbertBoundary.projectedBoundaryForm
        (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
        (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂) := by
    rw [← actualSingularDataForm_eq_projected,← actualSingularDataForm_eq_projected]
    exact hData
  have h := coerciveExtendedSource_exterior_eq_of_boundaryForm_eq
    (X := partialDirichletH1 O S) (Z := BoundaryData D 2) B (exteriorInnerTrace D O S)
    (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
    (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁)
    (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
    (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂) hB hForms
  exact congrArg (fun Q : StrongDual ℝ (partialDirichletH1 O S) →L[ℝ] partialDirichletH1 O S => Q ell) h

end WeightedCalderon.PhysicalExterior
