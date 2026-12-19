module

public import SmoothMatrixTests
public import NativeDerivativeTest

/-! True smooth compact matrix-flux tests for integration by parts against
an arbitrary native H1 state. Their support is DERIVED from the original
compact test germ; the literal divergence is the actual matrix operator.
AI-author Codex AI; Mathlib native test functions and the
attributed OpenAICalderon germ/product calculus retain their notices. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open CalderonN CalderonN.Elliptic CalderonN.Elliptic.CutoffCommutator
open scoped ContDiff Distributions

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrixFlux_component_tsupport_subset
    (a : Fin n → Fin n → E → ℝ) {Ω : Opens E} (φ : 𝓓(Ω,ℝ)) (i : Fin n) :
    tsupport (fun x => ∑ j : Fin n, a i j x * pd j (φ : E → ℝ) x) ⊆
      tsupport (φ : E → ℝ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hφ
  exact hx (by simp only [pd_eq_zero_of_not_mem_tsupport hφ,mul_zero,Finset.sum_const_zero])

 def matrixFluxTest (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {Ω : Opens E}
    (φ : 𝓓(Ω,ℝ)) (i : Fin n) : 𝓓(Ω,ℝ) :=
  ⟨(fun x => ∑ j : Fin n, a i j x * pd j (φ : E → ℝ) x),
    ContDiff.sum (fun j _ => (ha i j).mul (contDiff_pd φ.contDiff)),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (matrixFlux_component_tsupport_subset a φ i),
    (matrixFlux_component_tsupport_subset a φ i).trans φ.tsupport_subset⟩

 theorem matrixFluxTest_apply (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {Ω : Opens E}
    (φ : 𝓓(Ω,ℝ)) (i : Fin n) (x : E) :
    matrixFluxTest a ha φ i x =
      ∑ j : Fin n, a i j x * PDE.partialDeriv j (φ : E → ℝ) x := rfl

 theorem matrixFluxTest_divergence (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {Ω : Opens E}
    (φ : 𝓓(Ω,ℝ)) (x : E) :
    (∑ i : Fin n, PDE.partialDeriv i (matrixFluxTest a ha φ i : E → ℝ) x) =
      Lop a (φ : E → ℝ) x := rfl


end WeightedCalderon.DistributionRegularity
end
