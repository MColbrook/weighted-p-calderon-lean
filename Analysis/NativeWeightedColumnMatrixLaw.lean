module
public import NativeMetricGreenPowerColumnLaw
public import MetricPointMatrixTransport
public import NativeScalarMatrixAction
import Mathlib.Tactic

/-! A literal density-weighted native metric column law yields the exact
Lebesgue matrix law for the SAME unweighted column. True local integrability,
metric measure conversion and test action identities are constructed.
No column-L1 property is inferred from joint L1; the native caller supplies
its already derived genuine column data. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => X (m+1)

theorem native_weighted_metric_column_implies_matrix_point_law
    (Ω : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (Ω : Set E) g)
    (q : E) (f : E → ℝ)
    (hWeighted : LocallyIntegrableOn (fun x => f x*chartVolume g x) (Ω : Set E))
    (hLaw : ∀ phi : 𝓓(Ω,ℝ),
      Distribution.ofFun Ω (fun x => f x*chartVolume g x)
        (volume.restrict (Ω : Set E)) ⊤
        (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi)=phi q) :
    LocallyIntegrableOn f (Ω : Set E) ∧
    ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi⊆(Ω : Set E) →
      Integrable (fun x => f x*scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff g y i j) phi x) ∧
      (∫ x,f x*scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff g y i j) phi x)=phi q := by
  have hQuot := locallyIntegrableOn_div_metricDensity
    (Ω : Set E) Ω.isOpen g hg (fun x => f x*chartVolume g x) hWeighted
  have hEq : (fun x => (f x*chartVolume g x)/chartVolume g x)=ᵐ[volume.restrict (Ω : Set E)] f := by
    filter_upwards [self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx
    have hρ : chartVolume g x≠0 := (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'
    exact mul_div_cancel_right₀ (f x) hρ
  have hf : LocallyIntegrableOn f (Ω : Set E) :=
    (locallyIntegrableOn_congr hEq).mp hQuot
  refine ⟨hf,?_⟩
  intro phi hphi hc hs
  let phiN : 𝓓(Ω,ℝ) := ⟨phi,hphi,hc,hs⟩
  have hPN : (phiN : E → ℝ)=phi := rfl
  have hMetricInt := integrable_scalar_metric_laplace_test
    (Ω : Set E) Ω.isOpen g hg f phi hf hphi hc hs
  refine ⟨integrable_matrix_test_of_metric_laplace
    (Ω : Set E) Ω.isOpen g hg f phi hphi hs hMetricInt,?_⟩
  have hNative : Distribution.ofFun Ω (fun x => f x*chartVolume g x)
      (volume.restrict (Ω : Set E)) ⊤
      (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phiN)=
      ∫ x,f x*(-laplace g phi x) ∂chartVolumeMeasure (Ω : Set E) g := by
    rw [Distribution.ofFun_apply (hWeighted.mono_measure Measure.restrict_le_self),
      integral_chartVolume Ω.isOpen g hg]
    change (∫ x in (Ω : Set E),
      (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phiN) x*(f x*chartVolume g x))=_
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx
    rw [nativeMetricNegativeTestCLM_apply,hPN]
    change (-laplace g phi x)*(f x*chartVolume g x)=
      (f x*(-laplace g phi x))*chartVolume g x
    ring
  have hValue := hLaw phiN
  rw [hNative] at hValue
  exact (integral_scalarMatrixNegativeDivergence_metricVolume
    (Ω : Set E) Ω.isOpen g hg f phi hphi hs).trans hValue

end WeightedCalderon.DistributionRegularity
