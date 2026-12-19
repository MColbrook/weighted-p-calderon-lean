module

public import NativeTensorDistributionProjection
public import NativeCompactTestSource
public import Proof.CalderonN.Chart

/-! Native tensor tests with genuinely separated supports lie in the actual
 off-diagonal open domain. Consequently a TRUE off-diagonal restriction of a
 native product distribution evaluates their projection by its literal function
 integral. No column L1 or distribution-to-every-column inference is used.
Codex AI; Mathlib native test inclusions, actual
support topology and ofFun action are reused with attribution. -/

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

def nativeOffDiagonalDomain (S : Opens E) : Opens (E × E) :=
  ⟨CalderonN.OffDiagonal (S : Set E),
    (S.isOpen.preimage continuous_fst).inter
      ((S.isOpen.preimage continuous_snd).inter
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl)⟩

theorem nativeOffDiagonalDomain_le (S : Opens E) :
    nativeOffDiagonalDomain S ≤ nativeProductDomain S S :=
  fun _ hz => ⟨hz.1,hz.2.1⟩

def separatedNativeTensorTest
    (S Q : Opens E) (hQS : Q ≤ S) (f : 𝓓(S,ℝ))
    (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ))) (φ : 𝓓(Q,ℝ)) :
    𝓓(nativeOffDiagonalDomain S,ℝ) :=
  ⟨fun z => φ z.1*f z.2,
    (φ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
    ((φ.hasCompactSupport.prod f.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (tensorTest_tsupport_subset φ f)),by
      intro z hz
      have ht := tensorTest_tsupport_subset φ f hz
      refine ⟨hQS (φ.tsupport_subset ht.1),f.tsupport_subset ht.2,?_⟩
      intro he
      exact Set.disjoint_left.mp hsep (φ.tsupport_subset ht.1) (he.symm ▸ ht.2)⟩

theorem separatedNativeTensorTest_inclusion
    (S Q : Opens E) (hQS : Q ≤ S) (f : 𝓓(S,ℝ))
    (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ))) (φ : 𝓓(Q,ℝ)) :
    (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))
      (separatedNativeTensorTest S Q hQS f hsep φ) =
        nativeTensorTest S S (enlargeNativeTest hQS φ) f := by
  ext z
  change ((TestFunction.monoCLM ℝ (separatedNativeTensorTest S Q hQS f hsep φ) :
    𝓓(nativeProductDomain S S,ℝ)) : E × E → ℝ) z = _
  rw [TestFunction.monoCLM_apply]
  simp only [le_refl,nativeOffDiagonalDomain_le,and_self,ite_true]
  rfl

theorem nativeTensorProjection_offDiagonal_action
    (S Q : Opens E) (hQS : Q ≤ S) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (H : E × E → ℝ)
    (hH : LocallyIntegrableOn H (nativeOffDiagonalDomain S : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))))
    (hT : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S) H
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (f : 𝓓(S,ℝ)) (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ)))
    (φ : 𝓓(Q,ℝ)) :
    nativeTensorProjection S S T f (enlargeNativeTest hQS φ) =
      ∫ z, (φ z.1*f z.2)*H z
        ∂volume.restrict (nativeOffDiagonalDomain S : Set (E × E)) := by
  rw [nativeTensorProjection_apply,
    ← separatedNativeTensorTest_inclusion S Q hQS f hsep φ]
  change (T.comp (TestFunction.monoCLM ℝ))
    (separatedNativeTensorTest S Q hQS f hsep φ) = _
  rw [hT,Distribution.ofFun_apply hH]
  rfl

end WeightedCalderon.DistributionRegularity
end
