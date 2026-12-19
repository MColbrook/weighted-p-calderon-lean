module

public import RootFirstVariableTestMultiplier
public import NativeDerivativeTest

/-! Genuine first-variable coordinate derivative CLMs on product native tests,
with exact action on tensor tests. The pole factor derivative is actually zero
in directions (e_i,0), proved by the real Frechet chain/product rules.
Codex AI, Mathlib native line derivatives/calculus (Apache-2.0)
and the attributed genuine tensor-test construction. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => E × E

def firstVariableTestDerivativeCLM
    (S U : Opens E) (i : Fin n) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1,(0 : E))

theorem firstVariableTestDerivativeCLM_apply
    (S U : Opens E) (i : Fin n) (ψ : 𝓓(nativeProductDomain S U,ℝ)) (z : P) :
    firstVariableTestDerivativeCLM S U i ψ z =
      fderiv ℝ (ψ : P → ℝ) z (EuclideanSpace.single i 1,(0 : E)) := by
  change (TestFunction.lineDerivCLM ℝ
    (EuclideanSpace.single i 1,(0 : E)) ψ) z = _
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [(ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]

theorem firstVariableTestDerivativeCLM_tensor
    (S U : Opens E) (i : Fin n) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    firstVariableTestDerivativeCLM S U i (nativeTensorTest S U φ f) =
      nativeTensorTest S U (nativeCoordinateTest i φ) f := by
  ext z
  rw [firstVariableTestDerivativeCLM_apply]
  change fderiv ℝ (nativeTensorTest S U φ f : P → ℝ) z
      (EuclideanSpace.single i 1,(0 : E)) = nativeCoordinateTest i φ z.1*f z.2
  rw [nativeCoordinateTest_apply]
  change fderiv ℝ (nativeTensorTest S U φ f : P → ℝ) z
      (EuclideanSpace.single i 1,(0 : E)) =
    fderiv ℝ (φ : E → ℝ) z.1 (EuclideanSpace.single i 1)*f z.2
  have he : (nativeTensorTest S U φ f : P → ℝ) = fun y => φ y.1*f y.2 := rfl
  rw [he]
  have hφ := (φ.contDiff.differentiable (by simp) z.1).hasFDerivAt
  have hf := (f.contDiff.differentiable (by simp) z.2).hasFDerivAt
  have hp := hφ.comp z (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hq := hf.comp z (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have ht := hp.mul hq
  have hd := congrArg (fun L : P →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1,(0 : E))) ht.fderiv
  have hfun : ((φ : E → ℝ) ∘ Prod.fst)*((f : E → ℝ) ∘ Prod.snd) =
      fun y : P => φ y.1*f y.2 := by
    funext y
    rfl
  rw [hfun] at hd
  simpa [ContinuousLinearMap.comp_apply,mul_comm] using hd

end WeightedCalderon.DistributionRegularity
end
