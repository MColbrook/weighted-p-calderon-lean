module
public import SeparatedKernelIntegral

/-! True compact tensor Fubini for a kernel smooth on the ENTIRE product.
The compact smooth extension is constructed on the actual test support.
Adapted from the attributed separated-kernel proof, with no separation needed.
Mathlib Bochner Fubini and OpenAICalderon compact extension retain their
Apache-2.0/BSD-3-Clause attribution. New AI assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_smooth_kernel_tensor_integrable
    (S U : Opens E) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H ((S : Set E) ×ˢ (U : Set E)))
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    Integrable (fun z : E × E => (φ z.1*f z.2)*H z) := by
  have hK : IsCompact (tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ)) :=
    φ.hasCompactSupport.prod f.hasCompactSupport
  have hKO : tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ) ⊆
      ((S : Set E) ×ˢ (U : Set E)) :=
    fun _ hp => ⟨φ.tsupport_subset hp.1,f.tsupport_subset hp.2⟩
  obtain ⟨B,hB,_hBc,W,_hW,hKW,_hWO,hBH⟩ :=
    CalderonN.exists_contDiff_extension_near_compact
      (S.isOpen.prod U.isOpen) hK hKO hH
  have he (z : E × E) : (φ z.1*f z.2)*H z = (φ z.1*f z.2)*B z := by
    by_cases hz : z ∈ tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ)
    · rw [hBH (hKW hz)]
    · by_cases hx : z.1 ∈ tsupport (φ : E → ℝ)
      · have hy : z.2 ∉ tsupport (f : E → ℝ) := fun hy => hz ⟨hx,hy⟩
        rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,zero_mul,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul,zero_mul]
  have hc : Continuous (fun z : E × E => (φ z.1*f z.2)*B z) :=
    ((φ.contDiff.continuous.comp continuous_fst).mul
      (f.contDiff.continuous.comp continuous_snd)).mul hB.continuous
  have hcompact : HasCompactSupport (fun z : E × E => φ z.1*f z.2) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (tensorTest_tsupport_subset φ f)
  exact (hc.integrable_of_hasCompactSupport hcompact.mul_right).congr
    (Filter.Eventually.of_forall (fun z => (he z).symm))

theorem native_smooth_kernel_tensor_fubini
    (S U : Opens E) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H ((S : Set E) ×ˢ (U : Set E)))
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    (∫ z,(φ z.1*f z.2)*H z
      ∂volume.restrict (nativeProductDomain S U : Set (E × E))) =
      ∫ x,φ x*(∫ y,H (x,y)*f y) := by
  have hi := native_smooth_kernel_tensor_integrable S U H hH φ f
  have hz : ∀ z,z ∉ (nativeProductDomain S U : Set (E × E)) →
      (φ z.1*f z.2)*H z=0 := by
    intro z hnot
    have hn : z ∉ tsupport (nativeTensorTest S U φ f : E × E → ℝ) :=
      fun h => hnot ((nativeTensorTest S U φ f).tsupport_subset h)
    have he := image_eq_zero_of_notMem_tsupport hn
    change φ z.1*f z.2=0 at he
    rw [he,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hip : Integrable (fun z : E × E => (φ z.1*f z.2)*H z) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hi
  rw [Measure.volume_eq_prod,integral_prod _ hip]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (∫ y,φ x*f y*H (x,y))=φ x*(∫ y,H (x,y)*f y)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring))

theorem native_smooth_kernel_tensor_action
    (S U : Opens E) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H ((S : Set E) ×ˢ (U : Set E)))
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    Distribution.ofFun (nativeProductDomain S U) H
      (volume.restrict (nativeProductDomain S U : Set (E × E))) ⊤
      (nativeTensorTest S U φ f) = ∫ x,φ x*(∫ y,H (x,y)*f y) := by
  have hli : LocallyIntegrableOn H (nativeProductDomain S U : Set (E × E))
      (volume.restrict (nativeProductDomain S U : Set (E × E))) :=
    hH.continuousOn.locallyIntegrableOn (nativeProductDomain S U).isOpen.measurableSet
  rw [Distribution.ofFun_apply hli]
  exact native_smooth_kernel_tensor_fubini S U H hH φ f

end WeightedCalderon.DistributionRegularity
