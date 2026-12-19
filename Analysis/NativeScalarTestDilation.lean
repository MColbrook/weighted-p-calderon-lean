module

public import NativeTensorTests
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual fixed-support and native LF test pullback by a nonzero scalar dilation. Every derivative seminorm has the proved factor norm(c)^i; compact supports and LF continuity are constructed. These are test maps, not an assumed distribution covariance. Codex AI; Mathlib Apache-2.0 supported-test topology and derivative calculus are reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarPullbackCompact (c : ℝ) (K : Compacts E) : Compacts E :=
  ⟨(fun x : E => c⁻¹ • x) '' (K : Set E),
    K.isCompact.image (continuous_const.smul continuous_id)⟩

def supportedScalarPullbackCLM (c : ℝ) (hc : c ≠ 0) (K : Compacts E) :
    𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{scalarPullbackCompact c K}(E,ℝ) :=
  ContDiffMapSupportedIn.mkCLM (𝕜 := ℝ)
    (fun (f : 𝓓_{K}(E,ℝ)) x => f (c • x))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun f => f.contDiff.comp (c • ContinuousLinearMap.id ℝ E).contDiff)
    (fun f x hx => by
      apply f.zero_on_compl
      intro hcx
      apply hx
      refine ⟨c • x,hcx,?_⟩
      simp only [smul_smul,inv_mul_cancel₀ hc,one_smul])
    (fun i _ => by
      refine ⟨{i},‖c‖^i,pow_nonneg (norm_nonneg c) i,?_⟩
      intro f x _
      simp only [Finset.sup_singleton]
      rw [congrFun (iteratedFDeriv_comp_const_smul c (f.contDiff.of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)))) x,
        norm_smul,norm_pow]
      exact mul_le_mul_of_nonneg_left
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        (pow_nonneg (norm_nonneg c) i))

theorem supportedScalarPullbackCLM_apply (c : ℝ) (hc : c ≠ 0) (K : Compacts E)
    (f : 𝓓_{K}(E,ℝ)) (x : E) : supportedScalarPullbackCLM c hc K f x = f (c • x) := rfl

def nativeScalarPullbackTest (S U : Opens E) (c : ℝ) (hc : c ≠ 0)
    (hSU : ∀ x : E, c • x ∈ S → x ∈ U) (f : 𝓓(S,ℝ)) : 𝓓(U,ℝ) :=
  ⟨fun x => f (c • x), f.contDiff.comp (c • ContinuousLinearMap.id ℝ E).contDiff,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero c hc),by
      change tsupport ((f : E → ℝ) ∘ Homeomorph.smulOfNeZero c hc) ⊆ U
      rw [tsupport_comp_eq_preimage f (Homeomorph.smulOfNeZero c hc)]
      exact fun x hx => hSU x (f.tsupport_subset hx)⟩

def nativeScalarPullbackCLM (S U : Opens E) (c : ℝ) (hc : c ≠ 0)
    (hSU : ∀ x : E, c • x ∈ S → x ∈ U) : 𝓓(S,ℝ) →L[ℝ] 𝓓(U,ℝ) :=
  TestFunction.limitCLM ℝ (nativeScalarPullbackTest S U c hc hSU)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ (show
      (scalarPullbackCompact c K : Set E) ⊆ U from by
        rintro x ⟨y,hy,rfl⟩
        apply hSU
        change c • (c⁻¹ • y) ∈ (S : Set E)
        have hky : y ∈ (S : Set E) := hK hy
        simpa only [smul_smul,mul_inv_cancel₀ hc,one_smul] using hky)).comp
      (supportedScalarPullbackCLM c hc K))
    (fun K hK f => by ext x; rfl)

theorem nativeScalarPullbackCLM_apply (S U : Opens E) (c : ℝ) (hc : c ≠ 0)
    (hSU : ∀ x : E, c • x ∈ S → x ∈ U) (f : 𝓓(S,ℝ)) (x : E) :
    nativeScalarPullbackCLM S U c hc hSU f x = f (c • x) := rfl

end WeightedCalderon.DistributionRegularity
end
