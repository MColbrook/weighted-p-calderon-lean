module

public import RootFirstVariableTensorDerivative

/-! Actual compact smooth first-variable slices of native product tests,
and their genuine multiplier/coordinate-derivative commutation. Supports are
controlled by the ACTUAL compact first projection; no slicing certificate.
Codex AI, Mathlib support and Frechet calculus, existing notices. -/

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

def firstVariableSliceTest
    (S U : Opens E) (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) : 𝓓(S,ℝ) := by
  have hK : IsCompact (Prod.fst '' tsupport (ψ : P → ℝ)) :=
    ψ.hasCompactSupport.image continuous_fst
  have hs : tsupport (fun x => ψ (x,y)) ⊆ Prod.fst '' tsupport (ψ : P → ℝ) := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    exact ⟨(x,y),subset_tsupport _ hx,rfl⟩
  refine ⟨fun x => ψ (x,y),
    ψ.contDiff.comp (contDiff_id.prodMk contDiff_const),
    hK.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro x hx
  rcases hs hx with ⟨z,hz,rfl⟩
  exact (ψ.tsupport_subset hz).1

theorem firstVariableSliceTest_apply
    (S U : Opens E) (ψ : 𝓓(nativeProductDomain S U,ℝ)) (x y : E) :
    firstVariableSliceTest S U ψ y x = ψ (x,y) := rfl

theorem firstVariableSliceTest_multiplier
    (hn : 0 < n) (S U : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) :
    firstVariableSliceTest S U (firstVariableTestMultiplier hn S U w hw ψ) y =
      localNativeTestMultiplier hn S w hw (firstVariableSliceTest S U ψ y) := by
  ext x
  rfl

theorem firstVariableSliceTest_derivative
    (S U : Opens E) (i : Fin n) (ψ : 𝓓(nativeProductDomain S U,ℝ)) (y : E) :
    firstVariableSliceTest S U (firstVariableTestDerivativeCLM S U i ψ) y =
      nativeCoordinateTest i (firstVariableSliceTest S U ψ y) := by
  ext x
  change firstVariableTestDerivativeCLM S U i ψ (x,y) =
    nativeCoordinateTest i (firstVariableSliceTest S U ψ y) x
  rw [firstVariableTestDerivativeCLM_apply,nativeCoordinateTest_apply]
  change fderiv ℝ (ψ : P → ℝ) (x,y) (EuclideanSpace.single i 1,(0 : E)) =
    fderiv ℝ (fun t => ψ (t,y)) x (EuclideanSpace.single i 1)
  have hp := (ψ.contDiff.differentiable (by simp) (x,y)).hasFDerivAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)
  have hc := hp.comp x hi
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hc.fderiv
  simpa [Function.comp_def,ContinuousLinearMap.comp_apply] using hd.symm

theorem firstVariableSliceTest_derivative_apply
    (S U : Opens E) (i : Fin n) (ψ : 𝓓(nativeProductDomain S U,ℝ)) (x y : E) :
    firstVariableTestDerivativeCLM S U i ψ (x,y) =
      nativeCoordinateTest i (firstVariableSliceTest S U ψ y) x := by
  exact congrArg (fun φ : 𝓓(S,ℝ) => φ x) (firstVariableSliceTest_derivative S U i ψ y)

end WeightedCalderon.DistributionRegularity
end
