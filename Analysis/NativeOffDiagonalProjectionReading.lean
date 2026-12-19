module

public import SeparatedKernelIntegral
public import OffDiagonalSourceIntegrals

/-! A genuine off-diagonal function representative of a native product
 distribution gives the actual literal integral reading of its pole-test
 projection on every separated observation open set. All product integrability,
 Fubini, row-integral smoothness and support restriction are proved.
No every-column L1 claim, pole L2 or generic reference Green is assumed.
Codex AI; separately attributed actual off-diagonal
compact integration and Mathlib native ofFun action are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem separated_native_source_integral_smooth
    (S Q : Opens E) (hQS : Q ≤ S) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal (S : Set E)))
    (f : 𝓓(S,ℝ)) (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ))) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, H (x,y)*f y) (Q : Set E) := by
  apply (GreenSource.contDiffOn_offDiagonal_source_integral S.isOpen H hH
    f f.contDiff f.hasCompactSupport f.tsupport_subset).mono
  intro x hx
  exact ⟨hQS hx,fun hs => Set.disjoint_left.mp hsep hx hs⟩

theorem nativeTensorProjection_offDiagonal_reading
    (S Q : Opens E) (hQS : Q ≤ S) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal (S : Set E)))
    (hT : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S) H
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (f : 𝓓(S,ℝ)) (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ))) :
    (nativeTensorProjection S S T f).comp
        (TestFunction.monoCLM ℝ : 𝓓(Q,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun Q (fun x => ∫ y, H (x,y)*f y)
        (volume.restrict (Q : Set E)) ⊤ := by
  have hHI : LocallyIntegrableOn H (nativeOffDiagonalDomain S : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) :=
    hH.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain S).isOpen.measurableSet
  have hI : ContDiffOn ℝ ∞ (fun x => ∫ y, H (x,y)*f y) (Q : Set E) :=
    separated_native_source_integral_smooth S Q hQS H hH f hsep
  have hLI : LocallyIntegrableOn (fun x => ∫ y, H (x,y)*f y) (Q : Set E)
      (volume.restrict (Q : Set E)) :=
    hI.continuousOn.locallyIntegrableOn Q.isOpen.measurableSet
  ext φ
  change nativeTensorProjection S S T f (TestFunction.monoCLM ℝ φ) = _
  rw [← enlargeNativeTest_eq_monoCLM hQS,
    nativeTensorProjection_offDiagonal_action S Q hQS T H hHI hT f hsep φ,
    Distribution.ofFun_apply hLI]
  rw [separated_smooth_kernel_tensor_fubini S Q hQS H hH f hsep φ]
  have hz : ∀ x, x ∉ (Q : Set E) → φ x*(∫ y, H (x,y)*f y) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht)),zero_mul]
  simpa only [smul_eq_mul] using
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume) hz).symm

end WeightedCalderon.DistributionRegularity
end
