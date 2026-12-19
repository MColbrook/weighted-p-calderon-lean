module

public import RootFirstVariableTensorDerivative
public import NativeLocalMatrixOperatorCLM

/-! The actual first-variable negative-divergence matrix CLM on native PRODUCT
tests, with exact action on tensor tests. Every coefficient multiplier and
coordinate derivative is a genuine LF CLM; no tensor or continuity law is an
assumption. Codex AI, retaining existing Mathlib/PDEAtlas and
native tensor/local-operator attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def firstVariableMatrixFluxCLM
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) (i : Fin n) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) :=
  ∑ j : Fin n, (firstVariableTestMultiplier hn S U (a i j) (ha i j)).comp
    (firstVariableTestDerivativeCLM S U j)

theorem firstVariableMatrixFluxCLM_tensor
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) (i : Fin n)
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    firstVariableMatrixFluxCLM hn S U a ha i (nativeTensorTest S U φ f) =
      nativeTensorTest S U (nativeLocalMatrixFluxCLM hn S a ha i φ) f := by
  ext z
  simp only [firstVariableMatrixFluxCLM,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    firstVariableTestDerivativeCLM_tensor,firstVariableTestMultiplier_tensor,
    nativeTensorTest_apply,localNativeTestMultiplier_apply,
    nativeLocalMatrixFluxCLM_apply,nativeCoordinateTest_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

def firstVariableMatrixOperatorCLM
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) :=
  -∑ i : Fin n, (firstVariableTestDerivativeCLM S U i).comp
    (firstVariableMatrixFluxCLM hn S U a ha i)

theorem firstVariableMatrixOperatorCLM_tensor
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    firstVariableMatrixOperatorCLM hn S U a ha (nativeTensorTest S U φ f) =
      nativeTensorTest S U (nativeLocalMatrixOperatorCLM hn S a ha φ) f := by
  have hD (i : Fin n) :
      firstVariableTestDerivativeCLM S U i
        (firstVariableMatrixFluxCLM hn S U a ha i (nativeTensorTest S U φ f)) =
      nativeTensorTest S U
        (nativeCoordinateTest i (nativeLocalMatrixFluxCLM hn S a ha i φ)) f := by
    rw [firstVariableMatrixFluxCLM_tensor,firstVariableTestDerivativeCLM_tensor]
  ext z
  simp only [firstVariableMatrixOperatorCLM,ContinuousLinearMap.neg_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply,_root_.neg_apply,hD,
    nativeTensorTest_apply,nativeLocalMatrixOperatorCLM,ContinuousLinearMap.neg_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply,_root_.neg_apply]
  simp only [nativeCoordinateTest,Finset.sum_mul,neg_mul]

end WeightedCalderon.DistributionRegularity
end
