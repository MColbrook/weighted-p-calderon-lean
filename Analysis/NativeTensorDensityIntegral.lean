module

public import NativeTensorTests
public import CompactTestFamilyIntegral

/-! A true native tensor-annihilator vanishes on an ACTUAL compact integral of a genuinely smooth factorized family. The distribution/integral interchange is derived through the already proved finite-order Banach jet functional, rather than assumed or obtained by treating the LF space as normed. The factorization is literal equality of test functions; later mollifier constructions discharge it. This is an integral tool, NOT a tensor-density premise or a claimed full extensionality result. Codex AI, reusing its attributed actual LF finite-order/compact-integral proof and Mathlib Apache-2.0 calculus. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
variable {d : ℕ}
local notation "P" => EuclideanSpace ℝ (Fin d)

theorem native_tensor_annihilator_compact_family_integral
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ), T (nativeTensorTest S U φ f) = 0)
    (K : Compacts (E × F)) (hK : (K : Set (E × F)) ⊆ (nativeProductDomain S U : Set (E × F)))
    (H : P × (E × F) → ℝ) (hH : ContDiff ℝ ∞ H)
    (hSupport : ∀ p z, z ∉ (K : Set (E × F)) → H (p,z) = 0)
    (φ : P → 𝓓(S,ℝ)) (f : P → 𝓓(U,ℝ))
    (hFactor : ∀ p z, H (p,z) = φ p z.1 * f p z.2)
    (L : Set P) (hL : IsCompact L) :
    T (TestFunction.ofSupportedIn hK (compactTestIntegral K H hH hSupport L hL)) = 0 := by
  have hswap := (distribution_compact_family_integral
    (nativeProductDomain S U) T K hK H hH hSupport L hL).2
  rw [hswap]
  have hz (p : P) :
      T (TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport p)) = 0 := by
    have he : TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport p) =
        nativeTensorTest S U (φ p) (f p) := by
      ext z
      exact hFactor p z
    rw [he]
    exact hT (φ p) (f p)
  simp only [hz,integral_zero]

end WeightedCalderon.DistributionRegularity
end
