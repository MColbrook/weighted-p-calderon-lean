module
public import MetricKernelActualOffDiagonalReading
public import NativeTensorDensity
/-! Pointwise kernel uniqueness from actual compact tensor responses.
Real restricted product-volume support derives the native off-diagonal
function reading. Genuine LF tensor density then identifies the two
distributions; actual ofFun injectivity and continuity give equality
at EVERY distinct pair. No pole L2 or global row evaluation is assumed.
Codex AI; attributed native tensor density,
distribution injectivity and Mathlib actual measure support reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity CalderonN
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem actual_product_kernel_offDiagonal_reading
    (D : SmoothBoundedDomain (m+1)) (N : Opens E) (hND : N≤D.carrier)
    (T : 𝓓'(nativeProductDomain N N,ℝ)) (H : E×E→ℝ)
    (hH : ContDiffOn ℝ ∞ H (OffDiagonal (N : Set E)))
    (hRep : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=∫ z,Ψ z*H z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))) :
    T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain N) H
        (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) ⊤ := by
  have hOD : (nativeOffDiagonalDomain N : Set (E×E))⊆
      (D.carrier : Set E)×ˢ(D.carrier : Set E) :=
    fun z hz => ⟨hND hz.1,hND hz.2.1⟩
  have hON : nativeOffDiagonalDomain N≤nativeProductDomain N N :=
    fun z hz => ⟨hz.1,hz.2.1⟩
  have hli : LocallyIntegrableOn H (nativeOffDiagonalDomain N : Set (E×E))
      (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) :=
    hH.continuousOn.locallyIntegrableOn
      (nativeOffDiagonalDomain N).isOpen.measurableSet
  ext Ψ
  change T ((TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ)=_
  rw [hRep,Distribution.ofFun_apply hli]
  change (∫ z,((TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ) z*H z
      ∂(volume.restrict (D.carrier : Set E)).prod (volume.restrict (D.carrier : Set E)))=_
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  calc
    _ = ∫ z,Ψ z*H z
        ∂volume.restrict ((D.carrier : Set E)×ˢ(D.carrier : Set E)) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [native_test_inclusion_apply hON Ψ]
    _ = ∫ z,Ψ z*H z
        ∂volume.restrict (nativeOffDiagonalDomain N : Set (E×E)) := by
      have hz : ∀ z,z∉(nativeOffDiagonalDomain N : Set (E×E)) → Ψ z*H z=0 := by
        intro z h
        rw [image_eq_zero_of_notMem_tsupport (fun ht => h (Ψ.tsupport_subset ht)),zero_mul]
      have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := volume.restrict ((D.carrier : Set E)×ˢ(D.carrier : Set E))) hz
      simpa only [Measure.restrict_restrict (nativeOffDiagonalDomain N).isOpen.measurableSet,
        inter_eq_left.mpr hOD] using hi.symm
    _ = _ := by simp only [smul_eq_mul]

theorem actual_product_kernels_equal_of_tensor_readings
    (D : SmoothBoundedDomain (m+1)) (N : Opens E) (hND : N≤D.carrier)
    (T1 T2 : 𝓓'(nativeProductDomain N N,ℝ)) (H1 H2 : E×E→ℝ)
    (hH1 : ContDiffOn ℝ ∞ H1 (OffDiagonal (N : Set E)))
    (hH2 : ContDiffOn ℝ ∞ H2 (OffDiagonal (N : Set E)))
    (hRep1 : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T1 Ψ=∫ z,Ψ z*H1 z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (hRep2 : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T2 Ψ=∫ z,Ψ z*H2 z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (hTensor : ∀ φ f : SmoothTest N,
      T1 (nativeTensorTest N N φ f)=T2 (nativeTensorTest N N φ f)) :
    EqOn H1 H2 (OffDiagonal (N : Set E)) := by
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  have hT := native_distribution_eq_of_tensor_tests N N T1 T2 hTensor
  have hOff1 := actual_product_kernel_offDiagonal_reading D N hND T1 H1 hH1 hRep1
  have hOff2 := actual_product_kernel_offDiagonal_reading D N hND T2 H2 hH2 hRep2
  have hli1 : LocallyIntegrableOn H1 (nativeOffDiagonalDomain N : Set (E×E))
      (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) :=
    hH1.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain N).isOpen.measurableSet
  have hli2 : LocallyIntegrableOn H2 (nativeOffDiagonalDomain N : Set (E×E))
      (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) :=
    hH2.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain N).isOpen.measurableSet
  have he : Distribution.ofFun (nativeOffDiagonalDomain N) H1
        (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) ⊤=
      Distribution.ofFun (nativeOffDiagonalDomain N) H2
        (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) ⊤ := by
    rw [←hOff1,←hOff2,hT]
  have hae := Distribution.ofFun_injective hli1 hli2 he
  have hae' : H1 =ᵐ[volume.restrict (nativeOffDiagonalDomain N : Set (E×E))] H2 := by
    simpa only [Measure.restrict_restrict
      (nativeOffDiagonalDomain N).isOpen.measurableSet,inter_self] using hae
  exact Measure.eqOn_open_of_ae_eq hae' (nativeOffDiagonalDomain N).isOpen
    hH1.continuousOn hH2.continuousOn

end WeightedCalderon.PhysicalExterior
