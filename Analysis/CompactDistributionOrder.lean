module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Tactic

/-! A genuine distribution has finite differential order on every fixed
compact support. This is derived from its actual continuous linear action
and Mathlib's fixed-support test-function topology, with the exact finite
seminorm family retained. No finite-order certificate is assumed.
AI-author Codex AI; Mathlib's with-seminorm topology and
continuous-seminorm bound (Apache-2.0) are reused. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set TopologicalSpace
open scoped Distributions NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_compact_distribution_finite_order_bound
    (Ω : Opens E) (T : 𝓓'(Ω, ℝ)) (K : Compacts E) (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (s : Finset ℕ) (C : ℝ≥0), C ≠ 0 ∧
      ∀ φ : 𝓓_{K}(E,ℝ),
        ‖T (TestFunction.ofSupportedIn hKΩ φ)‖ ≤ (C : ℝ) *
          ((s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) := by
  let L : 𝓓_{K}(E,ℝ) →L[ℝ] ℝ :=
    T.comp (TestFunction.ofSupportedInCLM ℝ hKΩ)
  let q : Seminorm ℝ 𝓓_{K}(E,ℝ) := (normSeminorm ℝ ℝ).comp L.toLinearMap
  have hq : Continuous q := by
    change Continuous (fun φ => ‖L φ‖)
    exact L.continuous.norm
  obtain ⟨s,C,hC,hbound⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) q hq
  refine ⟨s,C,hC,?_⟩
  intro φ
  convert! hbound φ using 1 <;> simp [q,L,smul_eq_mul]


end WeightedCalderon.DistributionRegularity
end
