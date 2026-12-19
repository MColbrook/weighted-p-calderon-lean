module
public import GenericPairedBoundaryMetricL2Source
public import GenericPairedBoundaryMetricEnlargedSource
public import PairedPhysicalKernelPointTransport
public import ActualPatchedSourceKernel
import Mathlib.Tactic
/-! General equal bounded boundary forms compare the WHOLE exterior H1
graphs of the SAME selected enlarged H01 sources for EVERY rough metric-L2
forcing. Arbitrary entire closed interior Hilbert subspaces and bounded lifts
are preserved. The actual G_i/trace graph/source extensions remain explicit.
No p-specific DATA or source-equality certificate is assumed. The actual
weighted M/V factories construct these genuine observations in application.
Codex AI; attributed physical metric-L2 covariance,
Boundary's generic form reduction and true supported full-pair readouts reused. -/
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

theorem actual_bounded_boundary_forms_paired_patched_green_kernel_covariance
    (D Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1))
    (M1 : ClosedSubmodule ℝ Y1) (K1 : BoundaryData D 2 →L[ℝ] Y1)
    (M2 : ClosedSubmodule ℝ Y2) (K2 : BoundaryData D 2 →L[ℝ] Y2)
    (hDATA : HilbertBoundary.projectedBoundaryForm M1 K1 =
      HilbertBoundary.projectedBoundaryForm M2 K2)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓhat₁ : frontier (Dhat₁.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓhat₂ : frontier (Dhat₂.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hO₁ : E.source⊆Dhat₁.carrier) (hO₂ : E.target⊆Dhat₂.carrier)
    (hΓS : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (Space (m+1)))))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1)))) ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))))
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
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁))
    (G₁ : partialDirichletH1 ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))) × M1.toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG₁ : ∀ u z,restrictCLM E.open_source.measurableSet
      (subset_univ E.source) (G₁ (u,z))=u.val)
    (G₂ : partialDirichletH1 ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1)))) × M2.toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG₂ : ∀ u z,restrictCLM E.open_target.measurableSet
      (subset_univ E.target) (G₂ (u,z))=u.val)

    (hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂)) :
    letI : CompleteSpace M1.toSubmodule := M1.isClosed.completeSpace_coe
    letI : CompleteSpace M2.toSubmodule := M2.isClosed.completeSpace_coe
    let Q₁ := exteriorEnlargedH10Source Dhat₁ ⟨E.source,E.open_source⟩ hΓhat₁ A₁ hB₁
      M1.toSubmodule (K1.comp (exteriorInnerTrace D ⟨E.source,E.open_source⟩
        (frontier (Dhat₁.carrier : Set (Space (m+1)))))) G₁ hG₁
    let Q₂ := exteriorEnlargedH10Source Dhat₂ ⟨E.target,E.open_target⟩ hΓhat₂ A₂ hB₂
      M2.toSubmodule (K2.comp (exteriorInnerTrace D ⟨E.target,E.open_target⟩
        (frontier (Dhat₂.carrier : Set (Space (m+1)))))) G₂ hG₂
    ∀ (T₁ T₂ : Set (Space (m+1))),E.source ⊆ T₁ → E.target ⊆ T₂ →
      ∀ (cover₁ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₁,
          ∃ r : ActualSourceKernelRectangle Dhat₁ Q₁ T₁,q.1 ∈ r.V ∧ q.2 ∈ r.U)
        (cover₂ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₂,
          ∃ r : ActualSourceKernelRectangle Dhat₂ Q₂ T₂,q.1 ∈ r.V ∧ q.2 ∈ r.U),
        ∀ x y,x ∈ E.source → y ∈ E.source → x≠y →
          actualPatchedSourceKernel Dhat₁ Q₁ T₁ cover₁ (x,y) =
            actualPatchedSourceKernel Dhat₂ Q₂ T₂ cover₂ (E x,E y) := by
  letI : CompleteSpace M1.toSubmodule := M1.isClosed.completeSpace_coe
  letI : CompleteSpace M2.toSubmodule := M2.isClosed.completeSpace_coe
  obtain ⟨_hB₂,T,N₁,N₂,hT,hTi,hN₁,hN₂,hSources⟩ :=
    actual_bounded_boundary_forms_paired_enlarged_metric_source_covariance
      D Dhat₁ Dhat₂ M1 K1 M2 K2 hDATA E hE hEi hTarget hΓhat₁ hΓhat₂ hO₁ hO₂
      hΓS hΓT hFix J hJ g₁ g₂ hg₁ hg₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁ G₁ hG₁ G₂ hG₂
  dsimp only
  intro T₁ T₂ hOT₁ hOT₂ cover₁ cover₂ x y hx hy hne
  have hneE : E x≠E y := fun he => hne (E.injOn hx hy he)
  obtain ⟨r₁,hxV,hyU⟩ := cover₁ (x,y) ⟨hOT₁ hx,hOT₁ hy,hne⟩
  obtain ⟨r₂,hxV₂,hyU₂⟩ :=
    cover₂ (E x,E y) ⟨hOT₂ (E.map_source hx),hOT₂ (E.map_source hy),hneE⟩
  calc
    _ = r₁.kernel (x,y) :=
      actualPatchedSourceKernel_eq_on_rectangle _ _ T₁ cover₁ r₁ ⟨hxV,hyU⟩
    _ = r₂.kernel (E x,E y) :=
      actual_paired_source_kernel_rectangles_agree_at Dhat₁ Dhat₂ E hE hEi hTarget
        hO₁ hO₂ g₁ g₂ hg₁ hg₂ hMetric T hT N₁ N₂ hN₁ hN₂ _ _
        (fun F => (hSources F).2) T₁ T₂ r₁ r₂
        x y ⟨hxV,hx⟩ ⟨hyU,hy⟩ hxV₂ hyU₂
    _ = _ := (actualPatchedSourceKernel_eq_on_rectangle _ _ T₂ cover₂ r₂ ⟨hxV₂,hyU₂⟩).symm

end WeightedCalderon.PhysicalExterior
