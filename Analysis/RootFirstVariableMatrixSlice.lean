module

public import RootFirstVariableMatrixOperator
public import RootFirstVariableTestSlice

/-! ALL native product tests, not only tensor tests, commute with taking an
actual first-variable compact slice under the original local matrix operator.
Codex AI, genuine native LF/derivative constructions and Mathlib
finite-sum calculus with existing attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem firstVariableMatrixFluxCLM_slice
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) (i : Fin n)
    (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) :
    firstVariableSliceTest S U (firstVariableMatrixFluxCLM hn S U a ha i ψ) y =
      nativeLocalMatrixFluxCLM hn S a ha i (firstVariableSliceTest S U ψ y) := by
  ext x
  change firstVariableMatrixFluxCLM hn S U a ha i ψ (x,y) = _
  simp only [firstVariableMatrixFluxCLM,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    firstVariableTestMultiplier_apply,firstVariableSliceTest_derivative_apply,
    nativeLocalMatrixFluxCLM_apply,nativeCoordinateTest_apply]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem firstVariableMatrixOperatorCLM_slice
    (hn : 0 < n) (S U : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) :
    firstVariableSliceTest S U (firstVariableMatrixOperatorCLM hn S U a ha ψ) y =
      nativeLocalMatrixOperatorCLM hn S a ha (firstVariableSliceTest S U ψ y) := by
  have hD (i : Fin n) :
      firstVariableSliceTest S U
        (firstVariableTestDerivativeCLM S U i (firstVariableMatrixFluxCLM hn S U a ha i ψ)) y =
      nativeCoordinateTest i
        (nativeLocalMatrixFluxCLM hn S a ha i (firstVariableSliceTest S U ψ y)) := by
    rw [firstVariableSliceTest_derivative,firstVariableMatrixFluxCLM_slice]
  ext x
  have hDx (i : Fin n) :
      firstVariableTestDerivativeCLM S U i
        (firstVariableMatrixFluxCLM hn S U a ha i ψ) (x,y) =
      nativeCoordinateTest i
        (nativeLocalMatrixFluxCLM hn S a ha i (firstVariableSliceTest S U ψ y)) x :=
    congrArg (fun φ : 𝓓(S,ℝ) => φ x) (hD i)
  change firstVariableMatrixOperatorCLM hn S U a ha ψ (x,y) = _
  simp only [firstVariableMatrixOperatorCLM,ContinuousLinearMap.neg_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply,_root_.neg_apply,hDx,
    nativeLocalMatrixOperatorCLM,ContinuousLinearMap.neg_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply,_root_.neg_apply,nativeCoordinateTest]

end WeightedCalderon.DistributionRegularity
end
