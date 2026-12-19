module

public import NativeScalarTestDilation
public import NativeProductTestSwap

/-! Genuine native product-distribution dilation. The actual continuous test pullback is Psi(z/lambda), and the kernel distribution has the exact factor lambda^(-n-2), combining the scalar Green normalization and BOTH spatial Jacobians. No Green law, density representation or transport certificate is assumed here. Codex AI; actual LF/scalar test and Mathlib Apache-2.0 calculus reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeDilatedDomain (S : Opens E) (lam : ℝ) : Opens E :=
  ⟨{x : E | lam • x ∈ (S : Set E)},
    S.isOpen.preimage (lam • ContinuousLinearMap.id ℝ E).continuous⟩

def nativeProductDilationTestCLM (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0) :
    𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ) →L[ℝ]
      𝓓(nativeProductDomain S S,ℝ) :=
  nativeScalarPullbackCLM
    (nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam))
    (nativeProductDomain S S) lam⁻¹ (inv_ne_zero hlam) (by
      intro z hz
      change lam • (lam⁻¹ • z.1) ∈ (S : Set E) ∧
        lam • (lam⁻¹ • z.2) ∈ (S : Set E) at hz
      change z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E)
      simpa only [smul_smul,mul_inv_cancel₀ hlam,one_smul] using hz)

theorem nativeProductDilationTestCLM_apply (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ))
    (z : E × E) :
    nativeProductDilationTestCLM S lam hlam Ψ z = Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2) := rfl

theorem nativeProductDilationTestCLM_swap (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeProductDilationTestCLM S lam hlam
      (nativeProductTestSwap (nativeDilatedDomain S lam) (nativeDilatedDomain S lam) Ψ) =
      nativeProductTestSwap S S (nativeProductDilationTestCLM S lam hlam Ψ) := by
  ext z
  rfl

def nativeDilatedProductDistribution (S : Opens E) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (lam : ℝ) (hlam : lam ≠ 0) :
    𝓓'(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ) :=
  (lam^(n+2))⁻¹ • T.comp (nativeProductDilationTestCLM S lam hlam)

theorem nativeDilatedProductDistribution_apply (S : Opens E)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeDilatedProductDistribution S T lam hlam Ψ =
      (lam^(n+2))⁻¹ * T (nativeProductDilationTestCLM S lam hlam Ψ) := rfl

theorem nativeDilatedProductDistribution_symmetry (S : Opens E)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeDilatedProductDistribution S T lam hlam Ψ =
      nativeDilatedProductDistribution S T lam hlam
        (nativeProductTestSwap (nativeDilatedDomain S lam) (nativeDilatedDomain S lam) Ψ) := by
  rw [nativeDilatedProductDistribution_apply,nativeDilatedProductDistribution_apply,
    nativeProductDilationTestCLM_swap]
  exact congrArg (fun t : ℝ => (lam^(n+2))⁻¹*t) (hSym _)

end WeightedCalderon.DistributionRegularity
end
