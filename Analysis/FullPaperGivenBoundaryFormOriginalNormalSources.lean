module
public import FullPaperOriginalNormalFamilySourceBridge
public import FullPaperWeightedBoundaryFormSourceIdentification
public import ActualOriginalWeightedCommonCollarParameters
public import OriginalNormalJetGreenComparison
/-! The SAME pure given boundary form and ONE genuine original normal family
construct actual whole-exterior paired source/Green data, retaining product
charts and all point-potential witnesses. No native DATA equality is assumed.
Codex AI; actual variational, trace and selected Green parents are attributed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory SobolevSpace
open WeightedCalderon.GreenSource WeightedCalderon.PhysicalExterior
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (0 < m+1)] [NeZero (m+1)] [Fact (1≤ENNReal.ofReal p)]

theorem exists_superquadratic_normal_comparison_of_given_pure_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB₁ : IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B)
    (hB₂ : IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B)
    (F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hJets : OriginalFamilyNormalJetsMatch F) :
    let Fs := originalInwardNormalFamilyToSource D _ _ F;
    ∃ c : ActualOriginalMetricCommonCollar (toSourceDomain D)
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),
      c.normalFamily=Fs ∧ ActualOriginalCollarParameterHomeomorphs (toSourceDomain D) Fs c.delta ∧
      ActualOriginalSuperquadraticJoinedGreenPackage (toSourceDomain D) hp
        γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ c := by
  let Ds := toSourceDomain D
  let Fs := originalInwardNormalFamilyToSource D _ _ F
  have hDATA := actual_superquadratic_DATA_eq_of_same_pure_weighted_boundary_form
    D hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ B hB₁ hB₂
  obtain ⟨c,hcF,_hNon,hMatch₁,hMatch₂,hParam⟩ :=
    exists_actual_original_weighted_common_collar_with_parameter_homeomorphs
      Ds hn p (by linarith) γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ Fs
      (originalFamilyNormalJetsMatch_toSource D _ _ F hJets)
  refine ⟨c,hcF,hParam,?_⟩
  exact actual_original_superquadratic_joined_green_package_of_matching
    Ds hn hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂ hDATA c hMatch₁ hMatch₂

theorem exists_singular_normal_comparison_of_given_pure_boundary_form
    (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB₁ : IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B)
    (hB₂ : IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B)
    (F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂))
    (hJets : OriginalFamilyNormalJetsMatch F) :
    let Fs := originalInwardNormalFamilyToSource D _ _ F;
    ∃ c : ActualOriginalMetricCommonCollar (toSourceDomain D)
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),
      c.normalFamily=Fs ∧ ActualOriginalCollarParameterHomeomorphs (toSourceDomain D) Fs c.delta ∧
      ActualOriginalSingularJoinedGreenPackage (toSourceDomain D) hp hp2
        γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ c := by
  let Ds := toSourceDomain D
  let Fs := originalInwardNormalFamilyToSource D _ _ F
  have hDATA := actual_singular_DATA_eq_of_same_pure_weighted_boundary_form
    D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ B hB₁ hB₂
  obtain ⟨c,hcF,_hNon,hMatch₁,hMatch₂,hParam⟩ :=
    exists_actual_original_weighted_common_collar_with_parameter_homeomorphs
      Ds hn p hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ Fs
      (originalFamilyNormalJetsMatch_toSource D _ _ F hJets)
  refine ⟨c,hcF,hParam,?_⟩
  exact actual_original_singular_joined_green_package_of_matching
    Ds hn hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ haR₁ haR₂ hDATA c hMatch₁ hMatch₂

end PalomarPaper
