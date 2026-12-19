module

public import NativeTensorTests

/-! Genuine native product-test swap, including true smoothness, compactness,
product support and exact tensor/involution identities. This permits the actual
symmetry condition of a distribution kernel without an assumed operator law.
Codex AI; Mathlib homeomorphism support and genuine
native tests reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeProductTestSwap (S U : Opens E) (Ψ : 𝓓(nativeProductDomain S U,ℝ)) :
    𝓓(nativeProductDomain U S,ℝ) :=
  ⟨fun z => Ψ (z.2,z.1),
    Ψ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
    Ψ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.prodComm E E).isClosedEmbedding,by
      intro z hz
      have ht := tsupport_comp_subset_preimage (Ψ : E × E → ℝ) continuous_swap hz
      have hm := Ψ.tsupport_subset ht
      exact ⟨hm.2,hm.1⟩⟩

theorem nativeProductTestSwap_apply (S U : Opens E)
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) (z : E × E) :
    nativeProductTestSwap S U Ψ z = Ψ (z.2,z.1) := rfl

theorem nativeProductTestSwap_tensor (S U : Opens E) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    nativeProductTestSwap S U (nativeTensorTest S U φ f) = nativeTensorTest U S f φ := by
  ext z
  change φ z.2*f z.1 = f z.1*φ z.2
  ring

theorem nativeProductTestSwap_involutive (S U : Opens E)
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) :
    nativeProductTestSwap U S (nativeProductTestSwap S U Ψ) = Ψ := by
  ext z
  rfl

end WeightedCalderon.DistributionRegularity
end
