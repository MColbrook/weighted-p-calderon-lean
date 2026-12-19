module

public import NativeTensorTests
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual continuous fixed-support and native LF test translation. Supports
are translated compact sets and every derivative seminorm has factor one.
This constructs a test map, with no distributional covariance premise.
Adapted from the independently checked NativeScalarTestDilation construction
and Mathlib's Apache-2.0 test-function topology and translation derivatives.
Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def translationPullbackCompact (a : E) (K : Compacts E) : Compacts E :=
  ⟨(fun x : E => x - a) '' (K : Set E),
    K.isCompact.image (continuous_id.sub continuous_const)⟩

def supportedTranslationPullbackCLM (a : E) (K : Compacts E) :
    𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{translationPullbackCompact a K}(E,ℝ) :=
  ContDiffMapSupportedIn.mkCLM (𝕜 := ℝ)
    (fun (f : 𝓓_{K}(E,ℝ)) x => f (x+a))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun f => f.contDiff.comp (contDiff_id.add contDiff_const))
    (fun f x hx => by
      apply f.zero_on_compl
      intro hxa
      exact hx ⟨x+a,hxa,add_sub_cancel_right x a⟩)
    (fun i _ => by
      refine ⟨{i},1,zero_le_one,?_⟩
      intro f x _
      simp only [Finset.sup_singleton,one_mul]
      rw [iteratedFDeriv_comp_add_right]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

theorem supportedTranslationPullbackCLM_apply (a : E) (K : Compacts E)
    (f : 𝓓_{K}(E,ℝ)) (x : E) :
    supportedTranslationPullbackCLM a K f x = f (x+a) := rfl

def nativeTranslationPullbackTest (S U : Opens E) (a : E)
    (hSU : ∀ x : E, x+a ∈ S → x ∈ U) (f : 𝓓(S,ℝ)) : 𝓓(U,ℝ) :=
  ⟨fun x => f (x+a),f.contDiff.comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a),by
      change tsupport ((f : E → ℝ) ∘ Homeomorph.addRight a) ⊆ U
      rw [tsupport_comp_eq_preimage f (Homeomorph.addRight a)]
      exact fun x hx => hSU x (f.tsupport_subset hx)⟩

def nativeTranslationPullbackCLM (S U : Opens E) (a : E)
    (hSU : ∀ x : E, x+a ∈ S → x ∈ U) : 𝓓(S,ℝ) →L[ℝ] 𝓓(U,ℝ) :=
  TestFunction.limitCLM ℝ (nativeTranslationPullbackTest S U a hSU)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ (show
      (translationPullbackCompact a K : Set E) ⊆ U from by
        rintro x ⟨y,hy,rfl⟩
        apply hSU
        change y-a+a ∈ (S : Set E)
        simpa only [sub_add_cancel] using hK hy)).comp
      (supportedTranslationPullbackCLM a K))
    (fun K hK f => by ext x; rfl)

theorem nativeTranslationPullbackCLM_apply (S U : Opens E) (a : E)
    (hSU : ∀ x : E, x+a ∈ S → x ∈ U) (f : 𝓓(S,ℝ)) (x : E) :
    nativeTranslationPullbackCLM S U a hSU f x = f (x+a) := rfl

end WeightedCalderon.DistributionRegularity
end
