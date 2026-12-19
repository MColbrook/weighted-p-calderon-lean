module

public import NativeTensorTests
public import CompactTestFamilySmooth
public import Proof.CalderonN.EllipticCalculus

/-! Genuine separable compact cutoffs and LF translation-action smoothness for native tensor density. The translated test remains in ONE fixed compact support because the actual compact cutoff is fixed; actual distribution continuity derives its smooth parameter action through the proved finite-order Banach jet functional. The separable cutoffs are CONSTRUCTED on the true compact projections of a given test. No tensor density, convergence or smooth-action certificate is assumed. Codex AI; its checked native/finite-order foundations and pinned CalderonN plateau cutoff retain their attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter CalderonN
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeTensorTranslatedCutoffTest
    (S : Opens E) (U : Opens F) (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ))
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) (a : E × F) :
    𝓓(nativeProductDomain S U,ℝ) :=
  ⟨fun z => nativeTensorTest S U χ ξ z * Ψ (z+a),
    (nativeTensorTest S U χ ξ).contDiff.mul (Ψ.contDiff.comp (contDiff_id.add contDiff_const)),
    (nativeTensorTest S U χ ξ).hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (nativeTensorTest S U χ ξ).tsupport_subset⟩

theorem native_tensor_translated_cutoff_action_contDiff
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ)) (Ψ : 𝓓(nativeProductDomain S U,ℝ)) :
    ContDiff ℝ ∞ (fun a => T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ a)) := by
  let θ := nativeTensorTest S U χ ξ
  let K : Compacts (E × F) := ⟨tsupport (θ : E × F → ℝ),θ.hasCompactSupport⟩
  have hK : (K : Set (E × F)) ⊆ (nativeProductDomain S U : Set (E × F)) := θ.tsupport_subset
  let H : (E × F) × (E × F) → ℝ := fun z => θ z.2 * Ψ (z.2+z.1)
  have hH : ContDiff ℝ ∞ H :=
    (θ.contDiff.comp contDiff_snd).mul (Ψ.contDiff.comp (contDiff_snd.add contDiff_fst))
  have hSupport : ∀ a z, z ∉ (K : Set (E × F)) → H (a,z) = 0 := by
    intro a z hz
    change θ z * Ψ (z+a) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hs := distribution_compact_family_contDiff (nativeProductDomain S U) T K hK H hH hSupport
  have heq (a : E × F) :
      TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport a) =
        nativeTensorTranslatedCutoffTest S U χ ξ Ψ a := by
    ext z
    rfl
  simpa only [heq] using hs

theorem native_tensor_translated_cutoff_at_zero
    (S : Opens E) (U : Opens F) (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ))
    (Ψ : 𝓓(nativeProductDomain S U,ℝ))
    (hOne : ∀ z ∈ tsupport (Ψ : E × F → ℝ), χ z.1 = 1 ∧ ξ z.2 = 1) :
    nativeTensorTranslatedCutoffTest S U χ ξ Ψ 0 = Ψ := by
  ext z
  change (χ z.1 * ξ z.2) * Ψ (z+0) = Ψ z
  rw [add_zero]
  by_cases hz : z ∈ tsupport (Ψ : E × F → ℝ)
  · rw [(hOne z hz).1,(hOne z hz).2,one_mul,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

theorem exists_native_tensor_cutoffs_for_test
    {n m : ℕ} [NeZero n] [NeZero m]
    (S : Opens (EuclideanSpace ℝ (Fin n))) (U : Opens (EuclideanSpace ℝ (Fin m)))
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) :
    ∃ (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ)),
      (∀ z ∈ tsupport (Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ),
        χ z.1 = 1 ∧ ξ z.2 = 1) ∧
      nativeTensorTranslatedCutoffTest S U χ ξ Ψ 0 = Ψ := by
  let K := tsupport (Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  have hK : IsCompact K := Ψ.hasCompactSupport
  have hKS : Prod.fst '' K ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨z,hz,rfl⟩
    exact (Ψ.tsupport_subset hz).1
  have hKU : Prod.snd '' K ⊆ (U : Set (EuclideanSpace ℝ (Fin m))) := by
    rintro y ⟨z,hz,rfl⟩
    exact (Ψ.tsupport_subset hz).2
  obtain ⟨χ,hχ,hχc,hχS,hχone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff S.isOpen (hK.image continuous_fst) hKS
  obtain ⟨ξ,hξ,hξc,hξU,hξone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff U.isOpen (hK.image continuous_snd) hKU
  let χt : 𝓓(S,ℝ) := ⟨χ,hχ,hχc,hχS⟩
  let ξt : 𝓓(U,ℝ) := ⟨ξ,hξ,hξc,hξU⟩
  have hOne : ∀ z ∈ K, χt z.1 = 1 ∧ ξt z.2 = 1 := by
    intro z hz
    exact ⟨(hχone z.1 ⟨z,hz,rfl⟩).eq_of_nhds,(hξone z.2 ⟨z,hz,rfl⟩).eq_of_nhds⟩
  exact ⟨χt,ξt,hOne,native_tensor_translated_cutoff_at_zero S U χt ξt Ψ hOne⟩

end WeightedCalderon.DistributionRegularity
end
