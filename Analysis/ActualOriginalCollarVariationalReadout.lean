module
public import ActualOriginalMetricCommonCollar
public import ProjectedBoundaryQuadraticPolarization
/-! Exact all-rough variational consequences of the CONSTRUCTED collar.
Actual boundary quadratic equality is polarized, and true metric/H1/trace
covariance gives equality for EVERY continuous exterior load functional.
The whole original correction subspaces remain intact. Codex AI,
attributed generic full-source covariance; no native-execution oracle. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables
open scoped ContDiff Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {D : SmoothBoundedDomain (m+1)} {g₁ g₂ : MetricField (m+1)}

theorem actual_original_collar_enlarged_frontier_subset₁
    (c : ActualOriginalMetricCommonCollar D g₁ g₂) :
    frontier (c.enlarged₁.carrier : Set (X (m+1)))⊆frontier c.exterior.source := by
  rw [c.frontier_eq₁]
  exact subset_union_right

theorem actual_original_collar_enlarged_frontier_subset₂
    (c : ActualOriginalMetricCommonCollar D g₁ g₂) :
    frontier (c.enlarged₂.carrier : Set (X (m+1)))⊆frontier c.exterior.target := by
  rw [c.frontier_eq₂]
  exact subset_union_right

theorem actual_original_collar_original_frontier_subset₁
    (c : ActualOriginalMetricCommonCollar D g₁ g₂) :
    frontier (D.carrier : Set (X (m+1)))⊆frontier c.exterior.source := by
  rw [c.frontier_eq₁]
  exact subset_union_left

theorem actual_original_collar_original_frontier_subset₂
    (c : ActualOriginalMetricCommonCollar D g₁ g₂) :
    frontier (D.carrier : Set (X (m+1)))⊆frontier c.exterior.target := by
  rw [c.frontier_eq₂]
  exact subset_union_left

theorem actual_original_collar_all_dual_sources_of_boundary_quadratic_eq
    {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    (c : ActualOriginalMetricCommonCollar D g₁ g₂)
    (M₁ : ClosedSubmodule ℝ Y₁) (K₁ : BoundaryData D 2→L[ℝ]Y₁)
    (M₂ : ClosedSubmodule ℝ Y₂) (K₂ : BoundaryData D 2→L[ℝ]Y₂)
    (hQ : ∀ q : BoundaryData D 2,
      HilbertBoundary.projectedBoundaryForm M₁ K₁ q q=
        HilbertBoundary.projectedBoundaryForm M₂ K₂ q q) :
    letI : Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas;
    letI : Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas;
    letI : CompleteSpace M₁.toSubmodule := M₁.isClosed.completeSpace_coe;
    letI : CompleteSpace M₂.toSubmodule := M₂.isClosed.completeSpace_coe;
    ∀ ell : StrongDual ℝ
        (partialDirichletH1 ⟨c.exterior.source,c.exterior.open_source⟩
          (frontier (c.enlarged₁.carrier : Set (X (m+1))))),
      c.partial_equiv ((ExteriorHilbert.coerciveExtendedSource
        (exteriorMatrixForm ⟨c.exterior.target,c.exterior.open_target⟩
          (frontier (c.enlarged₂.carrier : Set (X (m+1)))) c.coefficient₂)
        M₂.toSubmodule
        (K₂.comp (exteriorInnerTrace D ⟨c.exterior.target,c.exterior.open_target⟩
          (frontier (c.enlarged₂.carrier : Set (X (m+1))))))
        c.form_coercive₂ (ell.comp c.partial_equiv.toContinuousLinearMap)).1)=
      (ExteriorHilbert.coerciveExtendedSource
        (exteriorMatrixForm ⟨c.exterior.source,c.exterior.open_source⟩
          (frontier (c.enlarged₁.carrier : Set (X (m+1)))) c.coefficient₁)
        M₁.toSubmodule
        (K₁.comp (exteriorInnerTrace D ⟨c.exterior.source,c.exterior.open_source⟩
          (frontier (c.enlarged₁.carrier : Set (X (m+1))))))
        c.form_coercive₁ ell).1 := by
  letI : Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas
  letI : Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas
  have hForms := HilbertBoundary.actual_projected_boundary_forms_eq_of_quadratic_eq
    M₁ K₁ M₂ K₂ hQ
  obtain ⟨_hB,hSources⟩ :=
    actual_bounded_boundary_forms_paired_exterior_source_covariance
      D M₁ K₁ M₂ K₂ hForms c.exterior c.exterior_smooth c.inverse_exterior_smooth
      c.target_bounded (actual_original_collar_original_frontier_subset₁ c)
      (actual_original_collar_original_frontier_subset₂ c) c.fixes_frontier
      (frontier (c.enlarged₁.carrier : Set (X (m+1))))
      (frontier (c.enlarged₂.carrier : Set (X (m+1))))
      c.partial_equiv c.partial_pullback c.normalFamily.model₁ c.metric₂
      c.metric_pullback c.coefficient₁ c.coefficient₂
      c.coefficient_reading₁ c.coefficient_reading₂ c.form_coercive₁
  exact hSources

end WeightedCalderon.GreenSource
