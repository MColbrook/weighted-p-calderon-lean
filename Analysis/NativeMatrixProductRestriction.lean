module
public import NativeProductDomainRestriction
public import RootFirstVariableMatrixSlice

/-! Actual arbitrary-matrix operator and native product-test restriction
calculus. ALL product tests commute with the literal first-variable
matrix operator, not only separated tensors. Actual function identities
also bind the local LF operator to the global compact-test operator.
Codex AI; attributed genuine native slice,
LF matrix, inclusion and tensor proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem firstVariableMatrixOperatorCLM_apply
    (hn : 0<n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (Ψ : 𝓓(nativeProductDomain S U,ℝ)) (x y : E) :
    firstVariableMatrixOperatorCLM hn S U a ha Ψ (x,y)=
      -(CalderonN.Elliptic.Lop a (fun t => Ψ (t,y)) x) := by
  have h := congrArg (fun φ : 𝓓(S,ℝ) => φ x)
    (firstVariableMatrixOperatorCLM_slice hn S U a ha Ψ y)
  exact h.trans (nativeLocalMatrixOperatorCLM_apply hn S a ha
    (firstVariableSliceTest S U Ψ y) x)

theorem firstVariableMatrixOperatorCLM_inclusion
    (hn : 0<n) (O S : Opens E) (h : O≤S)
    (a : Fin n → Fin n → E → ℝ)
    (haO : ∀ i j,ContDiffOn ℝ ∞ (a i j) (O : Set E))
    (haS : ∀ i j,ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (Ψ : 𝓓(nativeProductDomain O O,ℝ)) :
    firstVariableMatrixOperatorCLM hn S S a haS
      ((TestFunction.monoCLM ℝ :
        𝓓(nativeProductDomain O O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) Ψ)=
    (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain O O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))
      (firstVariableMatrixOperatorCLM hn O O a haO Ψ) := by
  have hP := nativeProductDomain_mono h
  have hΨ : (((TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain O O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) Ψ) :
      E×E → ℝ)=Ψ := funext (native_test_inclusion_apply hP Ψ)
  ext z
  rcases z with ⟨x,y⟩
  rw [firstVariableMatrixOperatorCLM_apply,native_test_inclusion_apply hP,
    firstVariableMatrixOperatorCLM_apply,hΨ]

theorem nativeTensorTest_inclusion
    (O S : Opens E) (h : O≤S) (φ f : 𝓓(O,ℝ)) :
    (TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain O O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))
      (nativeTensorTest O O φ f)=
    nativeTensorTest S S
      ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) φ)
      ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) f) := by
  ext z
  rw [native_test_inclusion_apply (nativeProductDomain_mono h),
    nativeTensorTest_apply,nativeTensorTest_apply,
    native_test_inclusion_apply h,native_test_inclusion_apply h]

theorem nativeLocalMatrixOperatorCLM_inclusion
    (hn : 0<n) (O S : Opens E) (h : O≤S)
    (a : Fin n → Fin n → E → ℝ)
    (haO : ∀ i j,ContDiffOn ℝ ∞ (a i j) (O : Set E))
    (haS : ∀ i j,ContDiffOn ℝ ∞ (a i j) (S : Set E)) (φ : 𝓓(O,ℝ)) :
    nativeLocalMatrixOperatorCLM hn S a haS
      ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) φ)=
    (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ))
      (nativeLocalMatrixOperatorCLM hn O a haO φ) := by
  have hφ : (((TestFunction.monoCLM ℝ :
      𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) φ) : E → ℝ)=φ :=
    funext (native_test_inclusion_apply h φ)
  ext x
  rw [nativeLocalMatrixOperatorCLM_apply,native_test_inclusion_apply h,
    nativeLocalMatrixOperatorCLM_apply,hφ]

theorem nativeLocalMatrixOperatorCLM_eq_global_test
    (hn : 0<n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (φ : 𝓓(S,ℝ)) :
    nativeLocalMatrixOperatorCLM hn S a (fun i j => (ha i j).contDiffOn) φ=
      matrixTestOperator a ha S φ := by
  ext x
  rw [nativeLocalMatrixOperatorCLM_apply]
  rfl

end WeightedCalderon.DistributionRegularity
