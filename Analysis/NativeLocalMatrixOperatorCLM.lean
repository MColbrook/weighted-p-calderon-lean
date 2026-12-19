module

public import LocalNativeTestMultiplier
public import NativeDerivativeTest
public import LocalSmoothMatrixTests

/-! The ORIGINAL locally smooth negative-divergence matrix differential
operator is an actual continuous linear map on the native LF test space.
Every multiplier and derivative CLM is genuine; the literal original operator
formula and equality with the constructed local compact test are proved.
No operator-continuity certificate is supplied. AI-author Codex
Codex AI; Mathlib derivative/multiplier/finite-sum CLMs are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeLocalMatrixFluxCLM
    (hn : 0 < n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) (i : Fin n) :
    𝓓(S,ℝ) →L[ℝ] 𝓓(S,ℝ) :=
  ∑ j : Fin n, (localNativeTestMultiplier hn S (a i j) (ha i j)).comp
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1))

theorem nativeLocalMatrixFluxCLM_apply
    (hn : 0 < n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (i : Fin n) (φ : 𝓓(S,ℝ)) (x : E) :
    nativeLocalMatrixFluxCLM hn S a ha i φ x =
      ∑ j : Fin n, a i j x*PDE.partialDeriv j (φ : E → ℝ) x := by
  simp only [nativeLocalMatrixFluxCLM,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ) x*a i j x = _
  have hd := nativeCoordinateTest_apply j φ x
  change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ) x = _ at hd
  rw [hd,mul_comm]

def nativeLocalMatrixOperatorCLM
    (hn : 0 < n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E)) :
    𝓓(S,ℝ) →L[ℝ] 𝓓(S,ℝ) :=
  -∑ i : Fin n, (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)).comp
    (nativeLocalMatrixFluxCLM hn S a ha i)

theorem nativeLocalMatrixOperatorCLM_apply
    (hn : 0 < n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (φ : 𝓓(S,ℝ)) (x : E) :
    nativeLocalMatrixOperatorCLM hn S a ha φ x = -CalderonN.Elliptic.Lop a φ x := by
  simp only [nativeLocalMatrixOperatorCLM,ContinuousLinearMap.neg_apply,
    _root_.sum_apply,ContinuousLinearMap.comp_apply,
    _root_.neg_apply,_root_.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hd := nativeCoordinateTest_apply i (nativeLocalMatrixFluxCLM hn S a ha i φ) x
  change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)
    (nativeLocalMatrixFluxCLM hn S a ha i φ)) x = _ at hd
  rw [hd]
  change PDE.partialDeriv i (nativeLocalMatrixFluxCLM hn S a ha i φ : E → ℝ) x = _
  have he : (nativeLocalMatrixFluxCLM hn S a ha i φ : E → ℝ) =
      fun y => ∑ j : Fin n, a i j y*PDE.partialDeriv j (φ : E → ℝ) y := by
    funext y
    exact nativeLocalMatrixFluxCLM_apply hn S a ha i φ y
  rw [he]
  rfl

theorem nativeLocalMatrixOperatorCLM_eq_test
    (hn : 0 < n) (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (φ : 𝓓(S,ℝ)) :
    nativeLocalMatrixOperatorCLM hn S a ha φ = localMatrixTestOperator S a ha hs φ := by
  ext x
  exact nativeLocalMatrixOperatorCLM_apply hn S a ha φ x

end WeightedCalderon.DistributionRegularity
end
