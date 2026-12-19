module
public import ActualOriginalMetricCommonCollarFactory
public import ActualOriginalCollarVariationalReadout
public import OriginalNormalFamilyWeightedMatchingRoom
public import ActualSingularCanonicalPairedWholeExteriorPotentials
/-! The full actual joined Green/source package on the CONSTRUCTED common
collar. The ordinary predicate expands the complete previously proved package,
including both LF laws and the SAME selected-source point potentials.
It is an OUTPUT only, never an input certificate. Codex AI; actual paired
source/Green analysis attributed to Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

def ActualOriginalSingularCanonicalJoinedGreenPackage
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂)) : Prop :=
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas;
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas;

    let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)))
    let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)))
    let M₁ := actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁
    let M₂ := actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂
    let L₁ := actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁
      ⟨c.exterior.source,c.exterior.open_source⟩ S₁
    let L₂ := actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂
      ⟨c.exterior.target,c.exterior.open_target⟩ S₂
    ∃ (Z₁ : (partialDirichletH1 ⟨c.exterior.source,c.exterior.open_source⟩ S₁ × M₁.toSubmodule) →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₁ : ∀ u z,restrictCLM c.exterior.open_source.measurableSet (subset_univ c.exterior.source)
        (Z₁ (u,z))=u.val)
      (Z₂ : (partialDirichletH1 ⟨c.exterior.target,c.exterior.open_target⟩ S₂ × M₂.toSubmodule) →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he₂ : ∀ u z,restrictCLM c.exterior.open_target.measurableSet (subset_univ c.exterior.target)
        (Z₂ (u,z))=u.val),
      let Q₁ := exteriorEnlargedH10Source c.enlarged₁ ⟨c.exterior.source,c.exterior.open_source⟩ (actual_original_collar_enlarged_frontier_subset₁ c)
        c.coefficient₁ c.form_coercive₁ M₁.toSubmodule L₁ Z₁ he₁
      let Q₂ := exteriorEnlargedH10Source c.enlarged₂ ⟨c.exterior.target,c.exterior.open_target⟩ (actual_original_collar_enlarged_frontier_subset₂ c)
        c.coefficient₂ c.form_coercive₂ M₂.toSubmodule L₂ Z₂ he₂
      (∀ u z,(fun x => tensorSqrt p (γ₁ x) (a₁ x) (wkpGradientCLM (Z₁ (u,z)) x))
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          ((L₁ u+z.val : Lp (Space (m+1)) 2
            (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) : Space (m+1)→Space (m+1))) ∧
      (∀ u z,(fun x => tensorSqrt p (γ₂ x) (a₂ x) (wkpGradientCLM (Z₂ (u,z)) x))
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
          ((L₂ u+z.val : Lp (Space (m+1)) 2
            (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) : Space (m+1)→Space (m+1))) ∧
      ActualSingularFullPhysicalSourceConclusions D c.enlarged₁ ⟨c.exterior.source,c.exterior.open_source⟩
        p γ₁ a₁ c.coefficient₁ Q₁ ∧
      ActualSingularFullPhysicalSourceConclusions D c.enlarged₂ ⟨c.exterior.target,c.exterior.open_target⟩
        p γ₂ a₂ c.coefficient₂ Q₂ ∧
      ∃ (T₁ : Set (Space (m+1))) (GJ₁ : MetricField (m+1))
        (cover₁ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₁,
          ∃ r : ActualSourceKernelRectangle c.enlarged₁ Q₁ T₁,q.1 ∈ r.V ∧ q.2 ∈ r.U)
        (T₂ : Set (Space (m+1))) (GJ₂ : MetricField (m+1))
        (cover₂ : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T₂,
          ∃ r : ActualSourceKernelRectangle c.enlarged₂ Q₂ T₂,q.1 ∈ r.V ∧ q.2 ∈ r.U),
        let H₁ := actualPatchedSourceKernel c.enlarged₁ Q₁ T₁ cover₁
        let H₂ := actualPatchedSourceKernel c.enlarged₂ Q₂ T₂ cover₂
        (IsOpen T₁ ∧ c.exterior.source ⊆ T₁ ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T₁ ∧
        boundaryJoinedRegular D.carrier a₁
          (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₁ ∧
        T₁ ⊆ c.enlarged₁.carrier ∧ T₁ ⊆ exteriorAccessible D.carrier a₁ ∧
        CalderonN.SmoothMetric T₁ GJ₁ ∧ EqOn GJ₁ c.normalFamily.model₁ c.room₁ ∧
        EqOn GJ₁ (linearizedMetric p γ₁ a₁)
          (boundaryJoinedRegular D.carrier a₁
            (frontier (D.carrier : Set (Space (m+1))))) ∧
        CalderonN.GreenGerm T₁ GJ₁ H₁ ∧ LocallyIntegrableOn H₁ (T₁ ×ˢ T₁) volume ∧
        Measurable H₁ ∧ (∀ x y, H₁ (x,y) = H₁ (y,x)) ∧
        (∀ q, q ∉ CalderonN.OffDiagonal T₁ → H₁ q = 0) ∧
        ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₁ →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T₁ ∧
          (∀ f : SmoothTest c.enlarged₁.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q₁ (nativeCompactTestSource
                (c.enlarged₁.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H₁ (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (c.enlarged₁.carrier : Set (Space (m+1)))) ∧
              (∫ y,H₁ (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (c.enlarged₁.carrier : Set (Space (m+1))))=v x)) ∧
        (IsOpen T₂ ∧ c.exterior.target ⊆ T₂ ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T₂ ∧
        boundaryJoinedRegular D.carrier a₂
          (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₂ ∧
        T₂ ⊆ c.enlarged₂.carrier ∧ T₂ ⊆ exteriorAccessible D.carrier a₂ ∧
        CalderonN.SmoothMetric T₂ GJ₂ ∧ EqOn GJ₂ c.metric₂ c.room₂ ∧
        EqOn GJ₂ (linearizedMetric p γ₂ a₂)
          (boundaryJoinedRegular D.carrier a₂
            (frontier (D.carrier : Set (Space (m+1))))) ∧
        CalderonN.GreenGerm T₂ GJ₂ H₂ ∧ LocallyIntegrableOn H₂ (T₂ ×ˢ T₂) volume ∧
        Measurable H₂ ∧ (∀ x y, H₂ (x,y) = H₂ (y,x)) ∧
        (∀ q, q ∉ CalderonN.OffDiagonal T₂ → H₂ q = 0) ∧
        ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₂ →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T₂ ∧
          (∀ f : SmoothTest c.enlarged₂.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q₂ (nativeCompactTestSource
                (c.enlarged₂.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H₂ (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (c.enlarged₂.carrier : Set (Space (m+1)))) ∧
              (∫ y,H₂ (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (c.enlarged₂.carrier : Set (Space (m+1))))=v x)) ∧

        (∀ x y,x ∈ c.exterior.source → y ∈ c.exterior.source → x≠y → H₁ (x,y)=H₂ (c.exterior x,c.exterior y)) 

theorem actual_original_singular_canonical_joined_green_package_of_matching
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (hDATA : SingularSource.actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      SingularSource.actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hMatch₁ : ∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₁,∀ i j,
      divergenceCoeff c.normalFamily.model₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hMatch₂ : ∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₂,∀ i j,
      divergenceCoeff c.metric₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x) :
    ActualOriginalSingularCanonicalJoinedGreenPackage D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ c := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas
  exact exists_actual_singular_paired_whole_exterior_green_kernels_with_canonical_potentials
    D c.enlarged₁ c.enlarged₂ hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hDATA
    c.exterior c.exterior_smooth c.inverse_exterior_smooth c.target_bounded
    (actual_original_collar_enlarged_frontier_subset₁ c)
    (actual_original_collar_enlarged_frontier_subset₂ c)
    (fun _ hx => (c.exterior_eq₁ ▸ hx).1)
    (fun _ hx => (c.exterior_eq₂ ▸ hx).1)
    (actual_original_collar_original_frontier_subset₁ c)
    (actual_original_collar_original_frontier_subset₂ c)
    c.fixes_frontier c.partial_equiv c.partial_pullback
    c.normalFamily.model₁ c.metric₂ c.normalFamily.model_smooth₁ c.metric_smooth₂
    c.metric_pullback c.coefficient₁ c.coefficient₂
    c.coefficient_reading₁ c.coefficient_reading₂ c.form_coercive₁ c.form_coercive₂
    (exteriorMatrixForm_symmetric _ _ _ c.coefficient_symmetric₁)
    (exteriorMatrixForm_symmetric _ _ _ c.coefficient_symmetric₂)
    hn c.closure_inside₁ c.closure_inside₂ c.exterior_eq₁ c.exterior_eq₂
    c.frontier_eq₁ c.frontier_eq₂ haR₁ haR₂ c.room₁ c.room₂
    c.room_open₁ c.room_open₂
    (fun _ hx => c.room_contains₁ (Or.inl hx))
    (fun _ hx => c.room_contains₂ (Or.inl hx))
    (fun _ hx => c.room_contains₁ (Or.inr hx))
    (fun _ hx => c.room_contains₂ (Or.inr hx)) hMatch₁ hMatch₂

end WeightedCalderon.PhysicalExterior
