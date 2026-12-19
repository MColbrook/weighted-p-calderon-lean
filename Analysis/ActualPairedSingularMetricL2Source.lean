module
public import ActualPairedSingularExteriorSource
public import PhysicalPartialMetricL2Load
public import ExteriorMetricFormTransport
public import ExteriorNormedCoercivityTransport
public import ActualSingularExteriorSource
import Mathlib.Tactic
/-! Original ACTUAL quadratic DATA compare the SAME canonical full-pair exterior sources for EVERY genuine common rough metric-L2 forcing. The actual isometric physical source transform and both metric-density normalizers are CONSTRUCTED. Literal native exteriorMatrixSource and exact weighted M/K/lifts remain exposed; no desired load/source covariance certificate is supplied. Geometry/matching inputs are constructed by the selected measured source factory separately. Codex AI; attributed actual DATA/source comparison and true metric-L2/H1 load transport reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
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
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem actual_singular_DATA_paired_metric_L2_source_covariance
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
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ S₁ A₁)) :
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
          (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule
          (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ ⟨E.target,E.open_target⟩ S₂) (N₂ f)).1)=
        (exteriorMatrixSource ⟨E.source,E.open_source⟩ S₁ A₁ hB₁
          (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule
          (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ ⟨E.source,E.open_source⟩ S₁) (N₁ (T f))).1 := by
  obtain ⟨hB₂,hSources⟩ :=
    actual_singular_DATA_paired_exterior_source_covariance D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hDATA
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
