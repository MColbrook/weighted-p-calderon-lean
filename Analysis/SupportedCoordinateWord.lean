module

public import NativeDerivativeTest
public import PDE.FDeriv.PartialDeriv
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-! Actual fixed-support coordinate derivative-word CLMs on smooth tests.
Frechet derivative and postcomposition CLMs construct them; literal original
PDEAtlas partial derivative words identify their actions, including the empty
word. No derivative/continuity certificate. Codex AI;
Mathlib native test calculus and PDEAtlas Apache-2.0 coordinate words reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def supportedCoordinateDerivativeCLM (K : Compacts E) (i : Fin n) :
    𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{K}(E,ℝ) :=
  (ContDiffMapSupportedIn.postcompCLM
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤)

theorem supportedCoordinateDerivativeCLM_apply
    (K : Compacts E) (i : Fin n) (φ : 𝓓_{K}(E,ℝ)) (x : E) :
    supportedCoordinateDerivativeCLM K i φ x = PDE.partialDeriv i (φ : E → ℝ) x := by
  change (ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤ φ) x (EuclideanSpace.single i 1) = _
  rw [ContDiffMapSupportedIn.fderivCLM_apply_of_le (𝕜 := ℝ) (n := ⊤) (k := ⊤) φ (by simp)]
  rfl

def supportedCoordinateWordCLM (K : Compacts E) :
    List (Fin n) → 𝓓_{K}(E,ℝ) →L[ℝ] 𝓓_{K}(E,ℝ)
  | [] => ContinuousLinearMap.id ℝ _
  | i :: rest => (supportedCoordinateDerivativeCLM K i).comp (supportedCoordinateWordCLM K rest)

theorem supportedCoordinateWordCLM_apply
    (K : Compacts E) (a : List (Fin n)) (φ : 𝓓_{K}(E,ℝ)) :
    (supportedCoordinateWordCLM K a φ : E → ℝ) = PDE.iteratedPartialDeriv a (φ : E → ℝ) := by
  induction a with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [supportedCoordinateWordCLM,ContinuousLinearMap.comp_apply,
      supportedCoordinateDerivativeCLM_apply]
    rw [ih]
    rfl

end WeightedCalderon.DistributionRegularity
end
