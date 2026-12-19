module
public import ExteriorMetricFormTransport
public import ExteriorNormedCoercivityTransport
public import ExteriorEquivariantReducedSource
public import ExteriorInnerLifting
/-! General bounded boundary forms on the SAME abstract boundary trace space
compare genuine sources on TWO physical exterior realizations. True weak-H1
pullback, inner trace and actual metric energy derive all covariance.
Arbitrary complete interior Hilbert spaces/ENTIRE closed correction subspaces
and bounded lifts are retained. No p-specific DATA, minimum-energy or source
equality certificate. ALL exterior dual loads occur.
Codex AI; attributed physical Sobolev/trace/metric
transport and projected boundary-form variational uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert
open SobolevSpace.WeakChangeOfVariables
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {Y1 Y2 : Type*}
variable [NormedAddCommGroup Y1] [InnerProductSpace ℝ Y1] [CompleteSpace Y1]
variable [NormedAddCommGroup Y2] [InnerProductSpace ℝ Y2] [CompleteSpace Y2]

theorem actual_bounded_boundary_forms_paired_exterior_source_covariance
    (D : SmoothBoundedDomain (m+1))
    (M1 : ClosedSubmodule ℝ Y1) (K1 : BoundaryData D 2 →L[ℝ] Y1)
    (M2 : ClosedSubmodule ℝ Y2) (K2 : BoundaryData D 2 →L[ℝ] Y2)
    (hDATA : HilbertBoundary.projectedBoundaryForm M1 K1=
      HilbertBoundary.projectedBoundaryForm M2 K2)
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
    letI : CompleteSpace M1.toSubmodule := M1.isClosed.completeSpace_coe
    letI : CompleteSpace M2.toSubmodule := M2.isClosed.completeSpace_coe
    ∃ hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩ S₂ A₂),
      ∀ ell : StrongDual ℝ (partialDirichletH1 ⟨E.source,E.open_source⟩ S₁),
        J ((coerciveExtendedSource
          (exteriorMatrixForm ⟨E.target,E.open_target⟩ S₂ A₂)
          M2.toSubmodule
          (K2.comp (exteriorInnerTrace D ⟨E.target,E.open_target⟩ S₂))
          hB₂ (ell.comp J.toContinuousLinearMap)).1)=
        (coerciveExtendedSource
          (exteriorMatrixForm ⟨E.source,E.open_source⟩ S₁ A₁)
          M1.toSubmodule
          (K1.comp (exteriorInnerTrace D ⟨E.source,E.open_source⟩ S₁))
          hB₁ ell).1 := by
  letI : CompleteSpace M1.toSubmodule := M1.isClosed.completeSpace_coe
  letI : CompleteSpace M2.toSubmodule := M2.isClosed.completeSpace_coe
  let Ω1 : Opens (Space (m+1)) := ⟨E.source,E.open_source⟩
  let Ω2 : Opens (Space (m+1)) := ⟨E.target,E.open_target⟩
  let B1 := exteriorMatrixForm Ω1 S₁ A₁
  let B2 := exteriorMatrixForm Ω2 S₂ A₂
  have hCov : ∀ u v,B1 (J u) (J v)=B2 u v :=
    exteriorMatrixForm_covariance_of_actual_physical_pullback
      (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget S₁ S₂ J hJ
      g₁ g₂ hMetric A₁ A₂ hRep₁ hRep₂
  let hB2 := actual_normed_exterior_coercivity_of_equiv_energy
    (X₁ := partialDirichletH1 Ω1 S₁) (X₂ := partialDirichletH1 Ω2 S₂)
    J B1 B2 hB₁ hCov
  have hTrace : ∀ u,exteriorInnerTrace D Ω1 S₁ (J u)=
      exteriorInnerTrace D Ω2 S₂ u := by
    intro u
    change innerFractionalTrace D Ω1 (J u).val=innerFractionalTrace D Ω2 u.val
    rw [hJ u]
    exact actual_H1_pullback_inner_fractional_trace D E hE hEi hTarget
      hΓS hΓT hFix u.val
  refine ⟨hB2,?_⟩
  intro ell
  exact actual_reduced_source_covariance_of_boundary_DATA
    (X₁ := partialDirichletH1 Ω1 S₁) (X₂ := partialDirichletH1 Ω2 S₂)
    (Z := BoundaryData D 2) J B1 B2
    (exteriorInnerTrace D Ω1 S₁) (exteriorInnerTrace D Ω2 S₂)
    M1 K1 M2 K2 hB₁ hB2 hCov hTrace hDATA ell

end WeightedCalderon.PhysicalExterior
