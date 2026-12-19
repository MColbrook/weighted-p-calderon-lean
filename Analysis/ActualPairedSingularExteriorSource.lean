module
public import ExteriorMetricFormTransport
public import ExteriorNormedCoercivityTransport
public import ActualSingularExteriorSource
import Mathlib.Tactic
/-! Original ACTUAL quadratic DATA compares the genuine exterior
variational sources on TWO physical rooms. Actual weak Sobolev
pullback derives the literal matrix-form covariance and actual
fractional inner-trace transport. Coercivity on the second room is
CONSTRUCTED from the first. No source/minimum-energy/trace/form
equality certificate is supplied. Original weighted closures and
tensor lifts are retained. Paired enlarged H01/Green realization
and source metric matching remain separate.
Codex AI; accepted actual DATA/projection,
physical trace, matrix energy and coercive uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open SobolevSpace.WeakChangeOfVariables
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_singular_DATA_paired_exterior_source_covariance
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hDATA : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓS : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (Space (m+1)))))
    (S₁ S₂ : Set (Space (m+1)))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂ ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ S₁)
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ S₁ A₁)) :
    ∃ hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩ S₂ A₂),
      ∀ ell : StrongDual ℝ (partialDirichletH1 ⟨E.source,E.open_source⟩ S₁),
        J ((coerciveExtendedSource
          (exteriorMatrixForm ⟨E.target,E.open_target⟩ S₂ A₂)
          (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
          (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
            ⟨E.target,E.open_target⟩ S₂) hB₂ (ell.comp J.toContinuousLinearMap)).1)=
        (coerciveExtendedSource
          (exteriorMatrixForm ⟨E.source,E.open_source⟩ S₁ A₁)
          (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
          (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
            ⟨E.source,E.open_source⟩ S₁) hB₁ ell).1 := by
  let Ω₁ : Opens (Space (m+1)) := ⟨E.source,E.open_source⟩
  let Ω₂ : Opens (Space (m+1)) := ⟨E.target,E.open_target⟩
  let B₁ := exteriorMatrixForm Ω₁ S₁ A₁
  let B₂ := exteriorMatrixForm Ω₂ S₂ A₂
  have hCov : ∀ u v,B₁ (J u) (J v)=B₂ u v :=
    exteriorMatrixForm_covariance_of_actual_physical_pullback
      (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget S₁ S₂ J hJ
      g₁ g₂ hMetric A₁ A₂ hRep₁ hRep₂
  let hB₂ := actual_normed_exterior_coercivity_of_equiv_energy
    (X₁ := partialDirichletH1 Ω₁ S₁) (X₂ := partialDirichletH1 Ω₂ S₂) J B₁ B₂ hB₁ hCov
  have hTrace : ∀ u,exteriorInnerTrace D Ω₁ S₁ (J u)=exteriorInnerTrace D Ω₂ S₂ u := by
    intro u
    change innerFractionalTrace D Ω₁ (J u).val=innerFractionalTrace D Ω₂ u.val
    rw [hJ u]
    exact actual_H1_pullback_inner_fractional_trace D E hE hEi hTarget hΓS hΓT hFix u.val
  have hForms :
      HilbertBoundary.projectedBoundaryForm (B := BoundaryData D 2)
        (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
        (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁)=
      HilbertBoundary.projectedBoundaryForm (B := BoundaryData D 2)
        (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
        (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂) := by
    rw [←actualSingularDataForm_eq_projected,←actualSingularDataForm_eq_projected]
    exact hDATA
  refine ⟨hB₂,?_⟩
  intro ell
  exact actual_reduced_source_covariance_of_boundary_DATA
    (X₁ := partialDirichletH1 Ω₁ S₁) (X₂ := partialDirichletH1 Ω₂ S₂)
    (Z := BoundaryData D 2) J B₁ B₂ (exteriorInnerTrace D Ω₁ S₁) (exteriorInnerTrace D Ω₂ S₂)
    (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁)
    (actualSingularBoundaryLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁)
    (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂)
    (actualSingularBoundaryLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    hB₁ hB₂ hCov hTrace hForms ell

end WeightedCalderon.PhysicalExterior
