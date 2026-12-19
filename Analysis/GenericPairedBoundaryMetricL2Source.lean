module
public import GenericPairedExteriorBoundaryFormSource
public import PhysicalPartialMetricL2Load
public import ExteriorMetricFormTransport
public import ExteriorNormedCoercivityTransport
import Mathlib.Tactic
/-! General equal bounded boundary forms give actual paired exterior source
covariance for EVERY rough metric-L2 force. The actual L2 isometry, both rho
normalizers and ALL H1 dual-load covariance are constructed. Arbitrary ENTIRE
closed interior Hilbert subspaces and bounded boundary lifts are retained.
No p-specific DATA, smooth-force restriction or source-equality certificate.
Codex AI, reusing Boundary's general variational
comparison and the attributed actual physical metric/H1 load transport. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric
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

theorem actual_bounded_boundary_forms_paired_metric_L2_source_covariance
    (D : SmoothBoundedDomain (m+1))
    (M1 : ClosedSubmodule ℝ Y1) (K1 : BoundaryData D 2 →L[ℝ] Y1)
    (M2 : ClosedSubmodule ℝ Y2) (K2 : BoundaryData D 2 →L[ℝ] Y2)
    (hDATA : HilbertBoundary.projectedBoundaryForm M1 K1 =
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
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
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
    ∃ (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
          Lp ℝ 2 (metricVolumeMeasure E.source g₁))
      (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
      (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target),
      (∀ f,(T f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
        (fun x => f (E x))) ∧
      (∀ f,(T.symm f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.target g₂]
        (fun y => f (E.symm y))) ∧
      (∀ f,(N₁ f : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) E.source]
          (fun x => chartVolume g₁ x*f x)) ∧
      (∀ f,(N₂ f : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) E.target]
          (fun x => chartVolume g₂ x*f x)) ∧
      ∀ f : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
        J ((exteriorMatrixSource ⟨E.target,E.open_target⟩ S₂ A₂ hB₂
          M2.toSubmodule
          (K2.comp (exteriorInnerTrace D ⟨E.target,E.open_target⟩ S₂)) (N₂ f)).1)=
        (exteriorMatrixSource ⟨E.source,E.open_source⟩ S₁ A₁ hB₁
          M1.toSubmodule
          (K1.comp (exteriorInnerTrace D ⟨E.source,E.open_source⟩ S₁)) (N₁ (T f))).1 := by
  letI : CompleteSpace M1.toSubmodule := M1.isClosed.completeSpace_coe
  letI : CompleteSpace M2.toSubmodule := M2.isClosed.completeSpace_coe
  obtain ⟨hB₂,hSources⟩ :=
    actual_bounded_boundary_forms_paired_exterior_source_covariance D M1 K1 M2 K2 hDATA
      E hE hEi hTarget hΓS hΓT hFix S₁ S₂ J hJ
      g₁ g₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁
  obtain ⟨T,N₁,N₂,hT,hTi,hN₁,hN₂,hLoads⟩ :=
    exists_actual_partial_metric_L2_dual_load_equivalence E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
      S₁ S₂ J hJ g₁ g₂ hg₁ hg₂ hMetric
  refine ⟨hB₂,T,N₁,N₂,hT,hTi,hN₁,hN₂,?_⟩
  intro f
  have h := hSources (exteriorL2Load ⟨E.source,E.open_source⟩ S₁ (N₁ (T f)))
  rw [hLoads f] at h
  simpa only [exteriorMatrixSource,ContinuousLinearMap.comp_apply] using h

end WeightedCalderon.PhysicalExterior
