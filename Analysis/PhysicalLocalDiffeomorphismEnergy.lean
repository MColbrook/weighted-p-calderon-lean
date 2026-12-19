module
public import PhysicalCollarEnergyCovariance
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! Actual C1 local physical diffeomorphisms preserve the literal
metric Dirichlet energy, with true set-integral and integrability
equivalence. Jacobian invertibility is DERIVED from actual local
inverse germs. These theorems assume actual scalar differentiability
on the target, not an energy/weak-chain/covariance certificate.
Codex AI; Mathlib actual Jacobian change of
variables and the attributed source metric calculus are reused.
Whole H1 pullback and the coupled source identification remain later. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN MeasureTheory
open scoped ContDiff Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

def physicalMetricDirichletDensity (g : MetricField n)
    (u v : X n → ℝ) (x : X n) : ℝ :=
  ∑ i,∑ j,divergenceCoeff g x i j * coordDeriv j u x * coordDeriv i v x

theorem local_physical_diffeomorphism_coordinate_det_ne_zero
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ 1 F F.source)
    (hFi : ContDiffOn ℝ 1 F.symm F.target)
    (x : X n) (hx : x∈F.source) :
    (coordinateJacobian F x).det≠0 := by
  have hd := ((hFi.contDiffAt (F.open_target.mem_nhds (F.map_source hx))).differentiableAt
    (by norm_num)).hasFDerivAt.comp x
      ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt
        (by norm_num)).hasFDerivAt
  have he : (F.symm ∘ F)=ᶠ[𝓝 x]id := by
    filter_upwards [F.open_source.mem_nhds hx] with y hy
    exact F.left_inv hy
  have hi := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hM := congrArg coordinateMatrix hi
  rw [coordinateMatrix_comp,coordinateMatrix_id] at hM
  intro hz
  have hdet := congrArg Matrix.det hM
  change ((coordinateJacobian F.symm (F x)) *
    coordinateJacobian F x).det=(1 : Mat n).det at hdet
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hdet
  exact zero_ne_one hdet

theorem physicalMetricDirichletDensity_local_pullback
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ 1 F F.source)
    (hFi : ContDiffOn ℝ 1 F.symm F.target)
    (g : MetricField n) (u v : X n → ℝ)
    (hu : DifferentiableOn ℝ u F.target) (hv : DifferentiableOn ℝ v F.target) :
    EqOn (physicalMetricDirichletDensity (pullbackMetric g F) (u ∘ F) (v ∘ F))
      (fun x => |(fderiv ℝ F x).det| *
        physicalMetricDirichletDensity g u v (F x)) F.source := by
  intro x hx
  have hp := physical_dirichlet_density_pullbackMetric g F u v x
    ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt (by norm_num))
    ((hu (F x) (F.map_source hx)).differentiableAt
      (F.open_target.mem_nhds (F.map_source hx)))
    ((hv (F x) (F.map_source hx)).differentiableAt
      (F.open_target.mem_nhds (F.map_source hx)))
    (local_physical_diffeomorphism_coordinate_det_ne_zero F hF hFi x hx)
  simpa only [physicalMetricDirichletDensity,coordinateJacobian,
    coordinateMatrix_det_eq,ContinuousLinearMap.det] using hp

theorem physicalMetricDirichletDensity_integral_local_pullback
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ 1 F F.source)
    (hFi : ContDiffOn ℝ 1 F.symm F.target)
    (g : MetricField n) (u v : X n → ℝ)
    (hu : DifferentiableOn ℝ u F.target) (hv : DifferentiableOn ℝ v F.target) :
    (∫ x in F.source,
      physicalMetricDirichletDensity (pullbackMetric g F) (u ∘ F) (v ∘ F) x) =
      ∫ y in F.target,physicalMetricDirichletDensity g u v y := by
  have hChange := integral_target_eq_integral_abs_det_fderiv_smul volume
    (fun x hx => ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt) (physicalMetricDirichletDensity g u v)
  rw [hChange]
  apply setIntegral_congr_fun F.open_source.measurableSet
  intro x hx
  simpa only [smul_eq_mul] using
    physicalMetricDirichletDensity_local_pullback F hF hFi g u v hu hv hx

theorem physicalMetricDirichletDensity_integrableOn_local_pullback
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ 1 F F.source)
    (hFi : ContDiffOn ℝ 1 F.symm F.target)
    (g : MetricField n) (u v : X n → ℝ)
    (hu : DifferentiableOn ℝ u F.target) (hv : DifferentiableOn ℝ v F.target) :
    IntegrableOn (physicalMetricDirichletDensity g u v) F.target ↔
      IntegrableOn
        (physicalMetricDirichletDensity (pullbackMetric g F) (u ∘ F) (v ∘ F))
        F.source := by
  have hChange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    F.open_source.measurableSet
    (fun x hx => ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt) F.injOn
      (physicalMetricDirichletDensity g u v)
  rw [F.image_source_eq_target] at hChange
  have he :
      (fun x => |(fderiv ℝ F x).det| • physicalMetricDirichletDensity g u v (F x))
        =ᵐ[volume.restrict F.source]
      physicalMetricDirichletDensity (pullbackMetric g F) (u ∘ F) (v ∘ F) := by
    filter_upwards [ae_restrict_mem F.open_source.measurableSet] with x hx
    simpa only [smul_eq_mul] using
      (physicalMetricDirichletDensity_local_pullback F hF hFi g u v hu hv hx).symm
  exact hChange.trans (integrable_congr he)

end WeightedCalderon.GreenSource
