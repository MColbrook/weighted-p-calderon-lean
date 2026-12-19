module
public import PhysicalH1PullbackGradient
public import PhysicalMatrixVectorEnergyCovariance
public import PhysicalLocalDiffeomorphismEnergy
import Mathlib.Tactic

/-! Actual H1 metric energy covariance through the pinned genuine
bounded Sobolev pullback. The full weak gradients obey the proved
chain rule; the literal energies, integrability and set integrals
are transported by the actual Jacobian. No smooth scalar or weak
covariance certificate is supplied. Codex AI,
with attributed PDEAtlas graph pullback and Mathlib change of variables. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables MeasureTheory Set Filter
open scoped Sobolev ENNReal ContDiff Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
variable {E : OpenPartialHomeomorph (X n) (X n)}

def physicalH1MetricDirichletDensity {Ω : Set (X n)}
    (g : MetricField n) (u v : WkpSpaceOn n 1 2 Ω) (x : X n) : ℝ :=
  ∑ i,∑ j,divergenceCoeff g x i j *
    wkpGradientCLM u x j * wkpGradientCLM v x i

theorem actual_H1_metric_energy_local_pullback_ae
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g : MetricField n) (u v : WkpSpaceOn n 1 2 E.target) :
    physicalH1MetricDirichletDensity (pullbackMetric g E)
      (boundedW1pPullbackCLM hE hEi hTarget u)
      (boundedW1pPullbackCLM hE hEi hTarget v) =ᵐ[domainMeasure n E.source]
      (fun x => |(fderiv ℝ E x).det| *
        physicalH1MetricDirichletDensity g u v (E x)) := by
  filter_upwards [actual_bounded_H1_pullback_gradient_ae hE hEi hTarget u,
    actual_bounded_H1_pullback_gradient_ae hE hEi hTarget v,
    ae_restrict_mem E.open_source.measurableSet] with x hu hv hx
  dsimp only [physicalH1MetricDirichletDensity]
  rw [hu,hv]
  have hh := physical_metric_vector_energy_pullback g E x
    (local_physical_diffeomorphism_coordinate_det_ne_zero E hE.contDiffOn hEi.contDiffOn x hx)
    (fun j => wkpGradientCLM u (E x) j) (fun i => wkpGradientCLM v (E x) i)
  simpa only [coordinateJacobian,coordinateMatrix_det_eq,ContinuousLinearMap.det] using hh

theorem actual_H1_metric_energy_integral_local_pullback
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g : MetricField n) (u v : WkpSpaceOn n 1 2 E.target) :
    (∫ x in E.source,physicalH1MetricDirichletDensity (pullbackMetric g E)
      (boundedW1pPullbackCLM hE hEi hTarget u)
      (boundedW1pPullbackCLM hE hEi hTarget v) x) =
    ∫ y in E.target,physicalH1MetricDirichletDensity g u v y := by
  have hChange := integral_target_eq_integral_abs_det_fderiv_smul volume
    (fun x _ => (hE.differentiable (by norm_num) x).hasFDerivAt)
      (physicalH1MetricDirichletDensity g u v)
  exact (integral_congr_ae (actual_H1_metric_energy_local_pullback_ae
    hE hEi hTarget g u v)).trans (by simpa only [smul_eq_mul] using hChange.symm)

theorem actual_H1_metric_energy_integrableOn_local_pullback
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (g : MetricField n) (u v : WkpSpaceOn n 1 2 E.target) :
    IntegrableOn (physicalH1MetricDirichletDensity g u v) E.target ↔
      IntegrableOn (physicalH1MetricDirichletDensity (pullbackMetric g E)
        (boundedW1pPullbackCLM hE hEi hTarget u)
        (boundedW1pPullbackCLM hE hEi hTarget v)) E.source := by
  have hChange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    E.open_source.measurableSet
    (fun x _ => (hE.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
    E.injOn (physicalH1MetricDirichletDensity g u v)
  rw [E.image_source_eq_target] at hChange
  have hAE := (actual_H1_metric_energy_local_pullback_ae hE hEi hTarget g u v).symm
  exact hChange.trans (integrable_congr (by simpa only [smul_eq_mul] using hAE))

end WeightedCalderon.GreenSource
