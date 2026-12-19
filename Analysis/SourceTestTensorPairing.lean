module

public import SuperquadraticTestDensity

/-! Literal actual DJ pairing of two genuine smooth compact tests in the
superquadratic weighted completion. The actual L2 weighted fields give
integrability; proved square-root symmetry identifies their inner product.
No source operator, global scalar H1 or inverse-action premise is used.
Codex AI; reuses the attributed tensor-square-root,
actual test-embedding and Mathlib L2 inner-product proofs. -/

@[expose] public section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem source_test_tensor_pairing (φ ψ : SmoothTest D.carrier) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
      (gradient (φ : Space (m+1) → ℝ) x),
      gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
      ⟪e φ,e ψ⟫_ℝ = ∫ x, ⟪fluxDerivative p (γ x) (a x)
        (gradient (φ : Space (m+1) → ℝ) x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
  have hpair : (fun x => ⟪(e φ).val x,(e ψ).val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x)
        (gradient (φ : Space (m+1) → ℝ) x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ := by
    filter_upwards [coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ,
      coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ,hγnonneg]
      with x hφ hψ hγx
    rw [hφ,hψ,tensorSqrt_inner p (γ x) (by linarith) hγx,
      fluxDerivative_symmetric,real_inner_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (e φ).val (e ψ).val).congr hpair,?_⟩
  change ⟪(e φ).val,(e ψ).val⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae hpair

end WeightedCalderon.SuperquadraticSource
end
