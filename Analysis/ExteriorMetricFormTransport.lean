module
public import ExteriorContinuousMatrixForm
public import PhysicalPartialDirichletEquivalence
public import ExteriorEquivariantReducedSource
import Mathlib.Tactic
/-! The literal native exterior matrix form is the ACTUAL metric
Dirichlet integral for every partial-H1 state. Genuine physical
Sobolev pullback and actual metric equality derive form covariance;
coercivity of the second actual exterior follows from the first.
No desired form/source covariance is assumed.
Codex AI; actual matrix-form integrals,
PDEAtlas weak graph pullback and metric Jacobian proof reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.ExteriorHilbert
open SobolevSpace.WeakChangeOfVariables
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]

theorem exteriorMatrixForm_physical_metric_integral
    (O : Opens (X (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1)))]
    (S : Set (X (m+1))) (g : MetricField (m+1))
    (A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (X (m+1))))
    (hRep : ∀ i j,(A i j : X (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) O] (fun x => divergenceCoeff g x i j))
    (u v : partialDirichletH1 O S) :
    IntegrableOn (physicalH1MetricDirichletDensity g u.val v.val) (O : Set (X (m+1))) ∧
    exteriorMatrixForm O S A u v=
      ∫ x in (O : Set (X (m+1))),physicalH1MetricDirichletDensity g u.val v.val x := by
  have h := exteriorMatrixForm_integral O S A u v
  have hCoeffs := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hRep i))
  have hAE :
      (fun x => ∑ i,∑ j,A i j x*wkpGradientCLM u.val x j*wkpGradientCLM v.val x i)
      =ᵐ[SobolevSpace.domainMeasure (m+1) O]
        physicalH1MetricDirichletDensity g u.val v.val := by
    filter_upwards [hCoeffs] with x hx
    unfold physicalH1MetricDirichletDensity
    simp only [hx]
  exact ⟨h.1.congr hAE,h.2.trans (integral_congr_ae hAE)⟩

theorem exteriorMatrixForm_covariance_of_actual_physical_pullback
    {E : OpenPartialHomeomorph (X (m+1)) (X (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (S₁ S₂ : Set (X (m+1)))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂ ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ S₁)
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM hE hEi hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : X (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : X (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (u v : partialDirichletH1 ⟨E.target,E.open_target⟩ S₂) :
    exteriorMatrixForm ⟨E.source,E.open_source⟩ S₁ A₁ (J u) (J v)=
      exteriorMatrixForm ⟨E.target,E.open_target⟩ S₂ A₂ u v := by
  rw [(exteriorMatrixForm_physical_metric_integral
      ⟨E.source,E.open_source⟩ S₁ g₁ A₁ hRep₁ (J u) (J v)).2,
    (exteriorMatrixForm_physical_metric_integral
      ⟨E.target,E.open_target⟩ S₂ g₂ A₂ hRep₂ u v).2]
  have hDensity : EqOn
      (physicalH1MetricDirichletDensity g₁ (J u).val (J v).val)
      (physicalH1MetricDirichletDensity (pullbackMetric g₂ E) (J u).val (J v).val)
      E.source := by
    intro x hx
    unfold physicalH1MetricDirichletDensity divergenceCoeff chartVolume
    rw [hMetric hx]
  calc
    _ = ∫ x in E.source,physicalH1MetricDirichletDensity
        (pullbackMetric g₂ E) (J u).val (J v).val x :=
      setIntegral_congr_fun E.open_source.measurableSet hDensity
    _ = _ := by
      rw [hJ u,hJ v]
      exact actual_H1_metric_energy_integral_local_pullback hE hEi hTarget g₂ u.val v.val

end WeightedCalderon.PhysicalExterior
