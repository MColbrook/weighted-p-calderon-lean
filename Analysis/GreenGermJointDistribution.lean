module
public import RootFirstVariableMetricPointwise
public import NativeProductTestSwap
public import NativeDistributionRestriction
public import Proof.CalderonN.Chart
public import Mathlib.MeasureTheory.Integral.Prod

/-! The true two-variable Schwartz distribution associated with a Green germ.
Actual joint local L1, including the diagonal, gives the native LF distribution.
Both Riemannian density factors are retained. Genuine compact slices and
Bochner Fubini prove the first-variable equation for EVERY product-domain
test; symmetry proves the second-variable equation. The metric need only be
smooth and positive on the actual open domain. No global metric extension,
tensor-density certificate, or supplied distribution equation is used.

Codex AI. The attributed native LF slice and
metric-operator calculus and Mathlib function distributions/Fubini are reused.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN CalderonN.Elliptic
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def actualMetricGreenKernelDistribution (S : Opens E) (g : MetricField n)
    (H : E × E → ℝ) : 𝓓'(nativeProductDomain S S,ℝ) :=
  Distribution.ofFun (nativeProductDomain S S)
    (fun z : E × E => chartVolume g z.1 * H z * chartVolume g z.2)
    (volume.restrict (nativeProductDomain S S : Set (E × E))) ⊤

theorem actualMetricGreenKernel_weighted_joint_locallyIntegrable
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (H : E × E → ℝ)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume) :
    LocallyIntegrableOn
      (fun z : E × E => chartVolume g z.1 * H z * chartVolume g z.2)
      ((S : Set E) ×ˢ (S : Set E)) volume := by
  have hρ := (contDiffOn_metric_volume hg).continuousOn
  have hρ₁ : ContinuousOn (fun z : E × E => chartVolume g z.1)
      ((S : Set E) ×ˢ (S : Set E)) :=
    hρ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hρ₂ : ContinuousOn (fun z : E × E => chartVolume g z.2)
      ((S : Set E) ×ˢ (S : Set E)) :=
    hρ.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have h := hJoint.mul_continuousOn (hρ₁.mul hρ₂)
    (S.isOpen.prod S.isOpen).isLocallyClosed
  simpa only [Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm] using h

theorem actualMetricGreenKernelDistribution_integrable_test
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (H : E × E → ℝ)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    Integrable
      (fun z : E × E => Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2))
      ((volume.restrict (S : Set E)).prod (volume.restrict (S : Set E))) := by
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  have hL : LocallyIntegrableOn
      (fun z : E × E => chartVolume g z.1 * H z * chartVolume g z.2)
      (nativeProductDomain S S : Set (E × E))
      (volume.restrict (nativeProductDomain S S : Set (E × E))) :=
    (actualMetricGreenKernel_weighted_joint_locallyIntegrable S g hg H hJoint).mono_measure Measure.restrict_le_self
  have hI := Ψ.integrable_smul hL
  simpa only [smul_eq_mul,nativeProductDomain] using! hI

theorem actualMetricGreenKernelDistribution_apply
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (H : E × E → ℝ)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    actualMetricGreenKernelDistribution S g H Ψ =
      ∫ z : E × E, Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2)
        ∂((volume.restrict (S : Set E)).prod (volume.restrict (S : Set E))) := by
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  have hL : LocallyIntegrableOn
      (fun z : E × E => chartVolume g z.1 * H z * chartVolume g z.2)
      (nativeProductDomain S S : Set (E × E))
      (volume.restrict (nativeProductDomain S S : Set (E × E))) :=
    (actualMetricGreenKernel_weighted_joint_locallyIntegrable S g hg H hJoint).mono_measure Measure.restrict_le_self
  exact Distribution.ofFun_apply hL

theorem actualMetricGreenKernelDistribution_swap
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (H : E × E → ℝ) (hG : GreenGerm (S : Set E) g H)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    actualMetricGreenKernelDistribution S g H Ψ =
      actualMetricGreenKernelDistribution S g H (nativeProductTestSwap S S Ψ) := by
  rw [actualMetricGreenKernelDistribution_apply S g hg H hJoint,
    actualMetricGreenKernelDistribution_apply S g hg H hJoint]
  calc
    _ = ∫ z : E × E, Ψ z.swap *
        (chartVolume g z.2 * H z.swap * chartVolume g z.1)
        ∂((volume.restrict (S : Set E)).prod (volume.restrict (S : Set E))) :=
      (integral_prod_swap
        (μ := volume.restrict (S : Set E)) (ν := volume.restrict (S : Set E))
        (fun z : E × E => Ψ z *
          (chartVolume g z.1 * H z * chartVolume g z.2))).symm
    _ = _ := by
      apply integral_congr_ae
      have hmem : ∀ᵐ z ∂((volume.restrict (S : Set E)).prod (volume.restrict (S : Set E))),
          z ∈ (S : Set E) ×ˢ (S : Set E) := by
        rw [Measure.prod_restrict,←Measure.volume_eq_prod]
        exact ae_restrict_mem (S.isOpen.prod S.isOpen).measurableSet
      filter_upwards [hmem] with z hz
      have hsym : H z.swap = H z := by
        by_cases he : z.1 = z.2
        · rcases z with ⟨x,y⟩
          dsimp at he ⊢
          subst y
          rfl
        · exact (hG.2.1 z ⟨hz.1,hz.2,he⟩).symm
      rw [nativeProductTestSwap_apply,hsym]
      change Ψ (z.2,z.1) * (chartVolume g z.2 * H z * chartVolume g z.1) = _
      ring

theorem actualMetricGreenKernelDistribution_first_variable_point_source
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (H : E × E → ℝ)
    (hG : GreenGerm (S : Set E) g H)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    actualMetricGreenKernelDistribution S g H
      (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict (S : Set E) := by
  let op := nativeFirstVariableMetricNegativeTestCLM hn S S g hg
  have hI := actualMetricGreenKernelDistribution_integrable_test S g hg H hJoint
    (op Ψ)
  have hrow (y : E) (hy : y ∈ (S : Set E)) :
      (∫ x, op Ψ (x,y) *
        (chartVolume g x * H (x,y) * chartVolume g y)
        ∂volume.restrict (S : Set E)) = Ψ (y,y) * chartVolume g y := by
    let φ := firstVariableSliceTest S S Ψ y
    have hp := (hG.2.2 y hy).2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    change (∫ x, H (x,y) * (-laplace g φ x) * chartVolume g x
      ∂volume.restrict (S : Set E)) = φ y at hp
    have hs (x : E) : op Ψ (x,y) = -laplace g φ x :=
      nativeFirstVariableMetricNegativeTestCLM_apply hn S S g hg Ψ x y
    calc
      _ = (∫ x, H (x,y) * (-laplace g φ x) * chartVolume g x
          ∂volume.restrict (S : Set E)) * chartVolume g y := by
        rw [←integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        change op Ψ (x,y) * (chartVolume g x * H (x,y) * chartVolume g y) =
          H (x,y) * (-laplace g φ x) * chartVolume g x * chartVolume g y
        rw [hs x]
        ring
      _ = Ψ (y,y) * chartVolume g y := by rw [hp]; rfl
  rw [actualMetricGreenKernelDistribution_apply S g hg H hJoint]
  calc
    _ = ∫ y, ∫ x, op Ψ (x,y) *
        (chartVolume g x * H (x,y) * chartVolume g y)
        ∂volume.restrict (S : Set E) ∂volume.restrict (S : Set E) :=
      integral_prod_symm _ hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with y hy
      exact hrow y hy

theorem actualMetricGreenKernelDistribution_second_variable_point_source
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (H : E × E → ℝ)
    (hG : GreenGerm (S : Set E) g H)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume)
    (Ψ : 𝓓(nativeProductDomain S S,ℝ)) :
    actualMetricGreenKernelDistribution S g H
      (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM hn S S g hg
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict (S : Set E) := by
  rw [←actualMetricGreenKernelDistribution_swap S g hg H hG hJoint]
  have h := actualMetricGreenKernelDistribution_first_variable_point_source
    hn S g hg H hG hJoint (nativeProductTestSwap S S Ψ)
  simpa only [nativeProductTestSwap_apply] using h

end WeightedCalderon.DistributionRegularity
