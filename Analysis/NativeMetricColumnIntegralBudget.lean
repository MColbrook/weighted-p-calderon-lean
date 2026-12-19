module
public import MetricNativeDistributionOperators
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Actual metric test actions of a locally integrable column are controlled by
its compact L1 mass and the literal test Laplacian. The support and integral
identities are proved, rather than supplied as source-action certificates.
New AI assembly Codex AI; Mathlib/native metric tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_metric_ofFun_action_compact_bound
    (hn : 0<n) (Ω : Opens E) (g : MetricField n)
    (hg : SmoothMetric (Ω : Set E) g)
    (H : E → ℝ) (hH : LocallyIntegrableOn H (Ω : Set E))
    (phi : 𝓓(Ω,ℝ)) (K : Set E) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set E))
    (hSupport : tsupport (phi : E → ℝ) ⊆ K)
    (D : ℝ) (hD : 0≤D)
    (hLap : ∀ x∈K,|laplace g phi x|≤D) :
    ‖Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
        (nativeMetricNegativeTestCLM hn Ω g hg phi)‖ ≤
      D*(∫ x in K,|H x|) := by
  let t : 𝓓(Ω,ℝ) := nativeMetricNegativeTestCLM hn Ω g hg phi
  have ht (x : E) : t x = -laplace g phi x :=
    nativeMetricNegativeTestCLM_apply hn Ω g hg phi x
  have hzero (x : E) (hx : x∉K) : t x=0 := by
    rw [ht]
    have hl : laplace g phi x=0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hx (hSupport (tsupport_laplace_subset g phi h)))
    rw [hl,neg_zero]
  have hHK : IntegrableOn H K := hH.integrableOn_compact_subset hKΩ hK
  have hInt : IntegrableOn (fun x => H x*t x) K :=
    hHK.mul_continuousOn t.contDiff.continuous.continuousOn hK
  have hIeq :
      Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤ t =
        ∫ x in K,H x*t x := by
    rw [Distribution.ofFun_apply (hH.mono_measure Measure.restrict_le_self)]
    change (∫ x in (Ω : Set E),t x*H x) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzero x (fun h => hx (hKΩ h)),zero_mul])]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun x hx => by rw [hzero x hx,zero_mul])]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  change ‖Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤ t‖≤_
  rw [hIeq]
  have hDInt : IntegrableOn (fun x => D*|H x|) K := by
    simpa only [IntegrableOn,Real.norm_eq_abs] using hHK.norm.const_mul D
  calc
    ‖∫ x in K,H x*t x‖ ≤ ∫ x in K,‖H x*t x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K,D*|H x| := by
      apply integral_mono_ae hInt.norm hDInt
      filter_upwards [self_mem_ae_restrict hK.measurableSet] with x hx
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,ht,abs_neg]
      exact (mul_le_mul_of_nonneg_left (hLap x hx) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
    _ = D*(∫ x in K,|H x|) := integral_const_mul _ _

end WeightedCalderon.DistributionRegularity
