module
public import NativeTranslationTests
public import NativeProductTestSwap
/-! Genuine native product-distribution translation by the same physical center
in both variables, with actual LF test pullback. The translation Jacobian is one.
Codex AI; reuses the attributed NativeProductDilation architecture. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeTranslatedDomain (S : Opens E) (a : E) : Opens E :=
  ⟨{x : E | x+a ∈ (S : Set E)},S.isOpen.preimage (continuous_id.add continuous_const)⟩

def nativeProductTranslationTestCLM (S : Opens E) (a : E) :
    𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ) →L[ℝ]
      𝓓(nativeProductDomain S S,ℝ) :=
  nativeTranslationPullbackCLM
    (nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a))
    (nativeProductDomain S S) (-a,-a) (by
      intro z hz
      change (z.1 + -a)+a ∈ (S : Set E) ∧ (z.2 + -a)+a ∈ (S : Set E) at hz
      change z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E)
      simpa only [neg_add_cancel_right] using hz)

theorem nativeProductTranslationTestCLM_apply (S : Opens E) (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ))
    (z : E × E) :
    nativeProductTranslationTestCLM S a Ψ z = Ψ (z.1-a,z.2-a) := rfl

theorem nativeProductTranslationTestCLM_swap (S : Opens E) (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeProductTranslationTestCLM S a
      (nativeProductTestSwap (nativeTranslatedDomain S a) (nativeTranslatedDomain S a) Ψ) =
      nativeProductTestSwap S S (nativeProductTranslationTestCLM S a Ψ) := by
  ext z
  rfl

def nativeTranslatedProductDistribution (S : Opens E) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (a : E) : 𝓓'(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ) :=
  T.comp (nativeProductTranslationTestCLM S a)

theorem nativeTranslatedProductDistribution_apply (S : Opens E)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeTranslatedProductDistribution S T a Ψ =
      T (nativeProductTranslationTestCLM S a Ψ) := rfl

theorem nativeTranslatedProductDistribution_symmetry (S : Opens E)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeTranslatedProductDistribution S T a Ψ =
      nativeTranslatedProductDistribution S T a
        (nativeProductTestSwap (nativeTranslatedDomain S a) (nativeTranslatedDomain S a) Ψ) := by
  rw [nativeTranslatedProductDistribution_apply,nativeTranslatedProductDistribution_apply,
    nativeProductTranslationTestCLM_swap]
  exact hSym _

end WeightedCalderon.DistributionRegularity
end
