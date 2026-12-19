module
public import NativeMetricGreenGlobalAction
public import NativeSmoothKernelTensor
public import NativeTensorDensity
public import NativeProductDomainRestriction
public import NativeMetricGreenDifferenceTestIntegrals

/-! Exact native product-distribution identification from actual source
potentials and their smooth annular difference. This generic bridge exposes
the source-difference identity; the raw Green wrapper derives it. Genuine
native tensor extensionality is PROVED, not assumed as a certificate.
Codex AI, reusing attributed Mathlib, actual native sources and density. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_distribution_of_source_difference
    (hn : 0<n) (S B V : Opens E) (hBS : B ≤ S) (hVB : V ≤ B)
    (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (hgB : SmoothMetric (B : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (TB : 𝓓'(nativeProductDomain B B,ℝ))
    (hTB : ∀ Ψ : 𝓓(nativeProductDomain B B,ℝ),
      TB (nativeFirstVariableMetricNegativeTestCLM hn B B g hgB Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (B : Set E))
    (C : E × E → ℝ) (hC : ContDiffOn ℝ ∞ C ((V : Set E) ×ˢ (V : Set E)))
    (hRep : ∀ f : 𝓓(V,ℝ), ∀ q ∈ (V : Set E),
      nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest (hVB.trans hBS) f) q -
        nativeMetricGreenSourcePotential hn B g hgB TB hTB (enlargeNativeTest hVB f) q =
          ∫ y,(chartVolume g y*f y)*C (q,y)) :
    T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) -
      TB.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ)) =
      Distribution.ofFun (nativeProductDomain V V)
        (fun z : E × E => chartVolume g z.1*C z*chartVolume g z.2)
        (volume.restrict (nativeProductDomain V V : Set (E × E))) ⊤ := by
  let hVS : V ≤ S := hVB.trans hBS
  have hρ : ContDiffOn ℝ ∞ (chartVolume g) (V : Set E) :=
    (contDiffOn_metric_volume hgB).mono hVB
  have hD : ContDiffOn ℝ ∞
      (fun z : E × E => chartVolume g z.1*C z*chartVolume g z.2)
      ((V : Set E) ×ˢ (V : Set E)) :=
    ((hρ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul hC).mul
      (hρ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  apply native_distribution_eq_of_tensor_tests V V
  intro φ f
  let φS := enlargeNativeTest hVS φ
  let fS := enlargeNativeTest hVS f
  let φB := enlargeNativeTest hVB φ
  let fB := enlargeNativeTest hVB f
  let uS := nativeMetricGreenSourcePotential hn S g hg T hT fS
  let uB := nativeMetricGreenSourcePotential hn B g hgB TB hTB fB
  have hIS : (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))
      (nativeTensorTest V V φ f) = nativeTensorTest S S φS fS := by
    ext z
    rw [native_test_inclusion_apply (nativeProductDomain_mono hVS)]
    rfl
  have hIB : (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain V V,ℝ) →L[ℝ] 𝓓(nativeProductDomain B B,ℝ))
      (nativeTensorTest V V φ f) = nativeTensorTest B B φB fB := by
    ext z
    rw [native_test_inclusion_apply (nativeProductDomain_mono hVB)]
    rfl
  change T ((TestFunction.monoCLM ℝ) (nativeTensorTest V V φ f)) -
    TB ((TestFunction.monoCLM ℝ) (nativeTensorTest V V φ f)) = _
  rw [hIS,hIB,nativeMetricGreenSourcePotential_tensor_pairing_global hn S g hg T hT,
    nativeMetricGreenSourcePotential_tensor_pairing_global hn B g hgB TB hTB,
    native_smooth_kernel_tensor_action V V _ hD φ f]
  have hiS : Integrable (fun x => φ x*(chartVolume g x*uS x)) :=
    (nativeMetricGreenDifference_compact_mul_integrable S _
      ((contDiffOn_metric_volume hg).mul
        (nativeMetricGreenSourcePotential_smooth hn S g hg T hT fS)) φS).congr (Filter.Eventually.of_forall (fun x => by
          change chartVolume g x*uS x*φ x=φ x*(chartVolume g x*uS x)
          ring))
  have hiB : Integrable (fun x => φ x*(chartVolume g x*uB x)) :=
    (nativeMetricGreenDifference_compact_mul_integrable B _
      ((contDiffOn_metric_volume hgB).mul
        (nativeMetricGreenSourcePotential_smooth hn B g hgB TB hTB fB)) φB).congr (Filter.Eventually.of_forall (fun x => by
          change chartVolume g x*uB x*φ x=φ x*(chartVolume g x*uB x)
          ring))
  change (∫ x,φ x*(chartVolume g x*uS x)) -
    (∫ x,φ x*(chartVolume g x*uB x)) =
      ∫ x,φ x*(∫ y,(chartVolume g x*C (x,y)*chartVolume g y)*f y)
  rw [← integral_sub hiS hiB]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (V : Set E)
  · have hr : uS x-uB x=∫ y,(chartVolume g y*f y)*C (x,y) := hRep f x hx
    have hinner : (∫ y,(chartVolume g x*C (x,y)*chartVolume g y)*f y) =
        chartVolume g x*(∫ y,(chartVolume g y*f y)*C (x,y)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [hinner,← hr]
    ring
  · have hz : φ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))
    simp only [hz,zero_mul,sub_self]

end WeightedCalderon.DistributionRegularity
