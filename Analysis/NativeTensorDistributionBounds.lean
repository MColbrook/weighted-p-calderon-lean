module

public import CompactTensorTests

/-! DERIVED fixed-support continuity budget for projecting an arbitrary native
distribution against a genuine compact smooth pole test. The actual compact
finite order of T and the actual tensor jet estimates provide the source
seminorm bound; it is not assumed as a projection certificate.
AI-author Codex AI; prior actual Mathlib LF/Hahn-Banach
finite-order and tensor calculus are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_native_tensor_projection_stage_bound
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E)) (f : 𝓓(U,ℝ)) :
    ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓_{K}(E,ℝ),
      ‖T (nativeTensorTest S U (TestFunction.ofSupportedIn hKS φ) f)‖ ≤
        C*(s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ := by
  obtain ⟨r,C,hC,hbound⟩ := exists_compact_distribution_pointwise_jet_bound
    (nativeProductDomain S U) T (tensorSourceCompact K f)
    (tensorSourceCompact_subset S U K hKS f)
  obtain ⟨B,hB,hjet⟩ := exists_compact_tensor_test_jet_bound K U f r
  refine ⟨Finset.Iic r,C*B,mul_nonneg hC hB,?_⟩
  intro φ
  rw [← compactTensorTest_native_eq S U K hKS f φ]
  have hM : 0 ≤ ((Finset.Iic r).sup
      (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ := apply_nonneg _ _
  have hb := hbound (compactTensorTest K f φ)
    (B*((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ)
    (mul_nonneg hB hM) (hjet φ)
  simpa only [mul_assoc] using hb

end WeightedCalderon.DistributionRegularity
end
