module

public import GreenKernelDistributions

/-! Genuine compact smooth product tests from two actual compact sources
on the same Euclidean regular region. The actual function is phi(x)psi(y);
compact support and support inside the full regular product are proved.
No separation or off-diagonal support condition is imposed.
Codex AI; reuses Mathlib support, smoothness and compactness. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions

 theorem compact_source_product_tsupport_subset {n : ℕ}
    (R : TopologicalSpace.Opens (Space n)) (φ ψ : SmoothTest R) :
    tsupport (fun z : Space n × Space n => φ z.1 * ψ z.2) ⊆
      tsupport (φ : Space n → ℝ) ×ˢ tsupport (ψ : Space n → ℝ) := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  change φ z.1 * ψ z.2 ≠ 0 at hz
  constructor
  · apply subset_tsupport (φ : Space n → ℝ)
    intro he
    exact hz (by rw [he,zero_mul])
  · apply subset_tsupport (ψ : Space n → ℝ)
    intro he
    exact hz (by rw [he,mul_zero])

 def compactSourceProductTest {n : ℕ}
    (R : TopologicalSpace.Opens (Space n)) (φ ψ : SmoothTest R) :
    𝓓(kernelProductDomain (R : Set (Space n)) R.isOpen,ℝ) where
  toFun z := φ z.1 * ψ z.2
  contDiff' := (φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  hasCompactSupport' :=
    (φ.hasCompactSupport.prod ψ.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (compact_source_product_tsupport_subset R φ ψ)
  tsupport_subset' := (compact_source_product_tsupport_subset R φ ψ).trans
    (fun z hz => ⟨φ.tsupport_subset hz.1,ψ.tsupport_subset hz.2⟩)

 theorem compactSourceProductTest_apply {n : ℕ}
    (R : TopologicalSpace.Opens (Space n)) (φ ψ : SmoothTest R)
    (x y : Space n) : compactSourceProductTest R φ ψ (x,y) = φ x * ψ y := rfl

end WeightedCalderon.GreenSource
end
