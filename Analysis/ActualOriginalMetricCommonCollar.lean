module
public import OriginalInwardMetricNormalFamily
public import GenericPairedExteriorBoundaryFormSource
public import ActualPartialDirichletOuterFaceRenaming
/-! Transparent OUTPUT data for the true original-metric common collar.
The fields spell out the actual chosen geodesic boundary/time strip,
enlarged domains, whole exterior partial-H1 spaces, literal native metric
coefficients, trace/pullback equivalence and original tensor matching.
No field is used as a final source hypothesis: the factory constructs
this record from ONE original metric normal-jet family.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables MeasureTheory
open scoped ContDiff Sobolev ENNReal Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

structure ActualOriginalMetricCommonCollar
    (D : SmoothBoundedDomain (m+1)) (gOriginal₁ gOriginal₂ : MetricField (m+1)) where
  normalFamily : OriginalInwardMetricNormalFamily D gOriginal₁ gOriginal₂
  normal_jets : letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))) := normalFamily.atlas;
    ∀ x : frontier (D.carrier : Set (X (m+1))),
      FaceRoomInwardNormalMetricJetsAgree gOriginal₁ gOriginal₂
        (normalFamily.pair x).e₁ (normalFamily.pair x).e₂ (normalFamily.pair x).S
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.flatProjection
          (normalFamily.atlas.chart (normalFamily.pair x).chartIndex (x : X (m+1))))
  delta : ℝ
  delta_pos : 0<delta
  exterior : OpenPartialHomeomorph (X (m+1)) (X (m+1))
  exterior_smooth : ContDiff ℝ ∞ exterior
  inverse_exterior_smooth : ContDiff ℝ ∞ exterior.symm
  source_bounded : Bornology.IsBounded exterior.source
  target_bounded : Bornology.IsBounded exterior.target
  source_parameter : exterior.source=
    sourceBoundarySharedNormalEndpoint (A := normalFamily.atlas)
      normalFamily.flow₁ normalFamily.model₁ ''
        ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-delta/2) 0)
  target_parameter : exterior.target=
    sourceBoundarySharedNormalEndpoint (A := normalFamily.atlas)
      normalFamily.flow₂ normalFamily.model₂ ''
        ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-delta/2) 0)
  same_foot_time : ∀ x : frontier (D.carrier : Set (X (m+1))),∀ t∈Ioo (-delta/2) 0,
    exterior (sourceBoundarySharedNormalEndpoint (A := normalFamily.atlas)
      normalFamily.flow₁ normalFamily.model₁ (x,t))=
    sourceBoundarySharedNormalEndpoint (A := normalFamily.atlas)
      normalFamily.flow₂ normalFamily.model₂ (x,t)
  enlarged₁ : SmoothBoundedDomain (m+1)
  enlarged₂ : SmoothBoundedDomain (m+1)
  closure_inside₁ : closure (D.carrier : Set (X (m+1)))⊆enlarged₁.carrier
  closure_inside₂ : closure (D.carrier : Set (X (m+1)))⊆enlarged₂.carrier
  exterior_eq₁ : exterior.source=
    (enlarged₁.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1)))
  exterior_eq₂ : exterior.target=
    (enlarged₂.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1)))
  frontier_eq₁ : frontier exterior.source=
    frontier (D.carrier : Set (X (m+1)))∪frontier (enlarged₁.carrier : Set (X (m+1)))
  frontier_eq₂ : frontier exterior.target=
    frontier (D.carrier : Set (X (m+1)))∪frontier (enlarged₂.carrier : Set (X (m+1)))
  fixes_frontier : EqOn exterior id (frontier (D.carrier : Set (X (m+1))))
  metric₂ : MetricField (m+1)
  metric_smooth₂ : SmoothMetric univ metric₂
  room₁ : Set (X (m+1))
  room₂ : Set (X (m+1))
  room_open₁ : IsOpen room₁
  room_open₂ : IsOpen room₂
  room_contains₁ : frontier (D.carrier : Set (X (m+1)))∪exterior.source⊆room₁
  room_contains₂ : frontier (D.carrier : Set (X (m+1)))∪exterior.target⊆room₂
  room_regular : room₁⊆normalFamily.room
  target_room_subset : room₂⊆room₁
  original_metric₁ : EqOn normalFamily.model₁ gOriginal₁
    ((D.carrier : Set (X (m+1)))∩room₁)
  original_metric₂ : EqOn metric₂ gOriginal₂
    ((D.carrier : Set (X (m+1)))∩room₂)
  metric_pullback : EqOn normalFamily.model₁ (pullbackMetric metric₂ exterior) exterior.source
  source_atlas : Boundary.C1ExtensionAtlas (m+1) exterior.source
  target_atlas : Boundary.C1ExtensionAtlas (m+1) exterior.target
  coefficient₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ exterior.source
  coefficient₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ exterior.target
  coefficient_reading₁ : ∀ i j,(coefficient₁ i j : X (m+1)→ℝ)
    =ᵐ[SobolevSpace.domainMeasure (m+1) exterior.source]
      (fun x => divergenceCoeff normalFamily.model₁ x i j)
  coefficient_reading₂ : ∀ i j,(coefficient₂ i j : X (m+1)→ℝ)
    =ᵐ[SobolevSpace.domainMeasure (m+1) exterior.target]
      (fun x => divergenceCoeff metric₂ x i j)
  coefficient_symmetric₁ : AESymmetricCoefficient coefficient₁
  coefficient_symmetric₂ : AESymmetricCoefficient coefficient₂
  form_coercive₁ : letI : Boundary.C1ExtensionAtlas (m+1) exterior.source := source_atlas;
    IsCoercive (exteriorMatrixForm ⟨exterior.source,exterior.open_source⟩
      (frontier (enlarged₁.carrier : Set (X (m+1)))) coefficient₁)
  form_coercive₂ : letI : Boundary.C1ExtensionAtlas (m+1) exterior.target := target_atlas;
    IsCoercive (exteriorMatrixForm ⟨exterior.target,exterior.open_target⟩
      (frontier (enlarged₂.carrier : Set (X (m+1)))) coefficient₂)
  partial_equiv : letI : Boundary.C1ExtensionAtlas (m+1) exterior.source := source_atlas;
    letI : Boundary.C1ExtensionAtlas (m+1) exterior.target := target_atlas;
    partialDirichletH1 ⟨exterior.target,exterior.open_target⟩
      (frontier (enlarged₂.carrier : Set (X (m+1)))) ≃L[ℝ]
    partialDirichletH1 ⟨exterior.source,exterior.open_source⟩
      (frontier (enlarged₁.carrier : Set (X (m+1))))
  partial_pullback : letI : Boundary.C1ExtensionAtlas (m+1) exterior.source := source_atlas;
    letI : Boundary.C1ExtensionAtlas (m+1) exterior.target := target_atlas;
    ∀ u,(partial_equiv u : H1SpaceOn (m+1) exterior.source)=
      boundedW1pPullbackCLM (exterior_smooth.of_le (by simp))
        (inverse_exterior_smooth.of_le (by simp)) target_bounded u.val
  partial_trace : letI : Boundary.C1ExtensionAtlas (m+1) exterior.source := source_atlas;
    letI : Boundary.C1ExtensionAtlas (m+1) exterior.target := target_atlas;
    ∀ u,innerFractionalTrace D ⟨exterior.source,exterior.open_source⟩
        (partial_equiv u : H1SpaceOn (m+1) exterior.source)=
      innerFractionalTrace D ⟨exterior.target,exterior.open_target⟩
        (u : H1SpaceOn (m+1) exterior.target)

end WeightedCalderon.GreenSource
