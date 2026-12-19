module
public import ActualOriginalMetricCommonCollarFactory
public import ActualOriginalCollarVariationalReadout
public import OriginalNormalFamilyWeightedMatchingRoom
public import ActualSuperquadraticPairedWholeExteriorPotentials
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

def ActualOriginalSuperquadraticJoinedGreenPackage
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂)) : Prop :=
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas;
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas;
      ∃ (T₁ : Set (Space (m+1))) (GJ₁ : MetricField (m+1))
      (hT₁ : IsOpen T₁) (hgJ₁ : SmoothMetric T₁ GJ₁)
      (T₂ : Set (Space (m+1))) (GJ₂ : MetricField (m+1))
      (hT₂ : IsOpen T₂) (hgJ₂ : SmoothMetric T₂ GJ₂),
      c.exterior.source ⊆ T₁ ∧ c.exterior.target ⊆ T₂ ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T₁ ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T₂ ∧
      boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₁ ∧
      boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₂ ∧
      T₁ ⊆ c.enlarged₁.carrier ∧ T₂ ⊆ c.enlarged₂.carrier ∧
      T₁ ⊆ exteriorAccessible D.carrier a₁ ∧
      T₂ ⊆ exteriorAccessible D.carrier a₂ ∧
      EqOn GJ₁ c.normalFamily.model₁ c.room₁ ∧ EqOn GJ₂ c.metric₂ c.room₂ ∧
      EqOn GJ₁ (linearizedMetric p γ₁ a₁)
        (boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))) ∧
      EqOn GJ₂ (linearizedMetric p γ₂ a₂)
        (boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))) ∧
      ∃ H₁ H₂ : (Space (m+1))×(Space (m+1))→ℝ,
        ((∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₁ →
        Nonempty (SuperquadraticCompactGreenWindow D c.enlarged₁ ⟨c.exterior.source,c.exterior.open_source⟩ hp γ₁ a₁ hγ₁ ha₁ c.coefficient₁ c.form_coercive₁ (actual_original_collar_enlarged_frontier_subset₁ c) T₁ GJ₁ K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D c.enlarged₁ ⟨c.exterior.source,c.exterior.open_source⟩ hp γ₁ a₁ hγ₁ ha₁ c.coefficient₁ c.form_coercive₁ (actual_original_collar_enlarged_frontier_subset₁ c) T₁ GJ₁ K,
          EqOn H₁ w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1))))) ∧
    let S : Opens (Space (m+1)) := ⟨T₁,hT₁⟩
    let D := actualMetricGreenKernelDistribution S GJ₁ H₁
    GreenGerm T₁ GJ₁ H₁ ∧ LocallyIntegrableOn H₁ (T₁ ×ˢ T₁) volume ∧
    Measurable H₁ ∧ (∀ x y, H₁ (x,y) = H₁ (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T₁ → H₁ q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : (Space (m+1)) × (Space (m+1)) =>
        Ψ z * (chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2))
        ((volume.restrict T₁).prod (volume.restrict T₁)) ∧
      D Ψ = ∫ z : (Space (m+1)) × (Space (m+1)),
        Ψ z * (chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2)
        ∂((volume.restrict T₁).prod (volume.restrict T₁))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₁ hgJ₁ Ψ) =
        ∫ x, Ψ (x,x) * chartVolume GJ₁ x ∂volume.restrict T₁) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₁ hgJ₁
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume GJ₁ x ∂volume.restrict T₁) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : (Space (m+1)) × (Space (m+1)) => chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧
        ((∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₂ →
        Nonempty (SuperquadraticCompactGreenWindow D c.enlarged₂ ⟨c.exterior.target,c.exterior.open_target⟩ hp γ₂ a₂ hγ₂ ha₂ c.coefficient₂ c.form_coercive₂ (actual_original_collar_enlarged_frontier_subset₂ c) T₂ GJ₂ K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D c.enlarged₂ ⟨c.exterior.target,c.exterior.open_target⟩ hp γ₂ a₂ hγ₂ ha₂ c.coefficient₂ c.form_coercive₂ (actual_original_collar_enlarged_frontier_subset₂ c) T₂ GJ₂ K,
          EqOn H₂ w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1))))) ∧
    let S : Opens (Space (m+1)) := ⟨T₂,hT₂⟩
    let D := actualMetricGreenKernelDistribution S GJ₂ H₂
    GreenGerm T₂ GJ₂ H₂ ∧ LocallyIntegrableOn H₂ (T₂ ×ˢ T₂) volume ∧
    Measurable H₂ ∧ (∀ x y, H₂ (x,y) = H₂ (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T₂ → H₂ q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : (Space (m+1)) × (Space (m+1)) =>
        Ψ z * (chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2))
        ((volume.restrict T₂).prod (volume.restrict T₂)) ∧
      D Ψ = ∫ z : (Space (m+1)) × (Space (m+1)),
        Ψ z * (chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2)
        ∂((volume.restrict T₂).prod (volume.restrict T₂))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₂ hgJ₂ Ψ) =
        ∫ x, Ψ (x,x) * chartVolume GJ₂ x ∂volume.restrict T₂) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₂ hgJ₂
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume GJ₂ x ∂volume.restrict T₂) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : (Space (m+1)) × (Space (m+1)) => chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧

        (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₁ →
          ∃ w : SuperquadraticCompactGreenWindow D c.enlarged₁
            ⟨c.exterior.source,c.exterior.open_source⟩ hp
            γ₁ a₁ hγ₁ ha₁ c.coefficient₁ c.form_coercive₁ (actual_original_collar_enlarged_frontier_subset₁ c) T₁ GJ₁ K,
            ∀ f : SmoothTest c.enlarged₁.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (c.enlarged₁.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₁ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (c.enlarged₁.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₁ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (c.enlarged₁.carrier : Set (Space (m+1))))=v x) ∧
        (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₂ →
          ∃ w : SuperquadraticCompactGreenWindow D c.enlarged₂
            ⟨c.exterior.target,c.exterior.open_target⟩ hp
            γ₂ a₂ hγ₂ ha₂ c.coefficient₂ c.form_coercive₂ (actual_original_collar_enlarged_frontier_subset₂ c) T₂ GJ₂ K,
            ∀ f : SmoothTest c.enlarged₂.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (c.enlarged₂.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₂ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (c.enlarged₂.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₂ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (c.enlarged₂.carrier : Set (Space (m+1))))=v x) ∧
        (∀ x y,x ∈ c.exterior.source → y ∈ c.exterior.source → x≠y → H₁ (x,y)=H₂ (c.exterior x,c.exterior y)) 

theorem actual_original_superquadratic_joined_green_package_of_matching
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 2<p)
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
    (hDATA : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (c : ActualOriginalMetricCommonCollar D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hMatch₁ : ∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₁,∀ i j,
      divergenceCoeff c.normalFamily.model₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hMatch₂ : ∀ x∈(D.carrier : Set (Space (m+1)))∩c.room₂,∀ i j,
      divergenceCoeff c.metric₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x) :
    ActualOriginalSuperquadraticJoinedGreenPackage D hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ c := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.source := c.source_atlas
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) c.exterior.target := c.target_atlas
  exact exists_actual_superquadratic_paired_whole_exterior_green_distributions_with_potentials
    D c.enlarged₁ c.enlarged₂ hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hDATA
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
