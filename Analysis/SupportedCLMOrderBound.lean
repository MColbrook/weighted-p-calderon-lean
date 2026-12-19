module

public import CompactDistributionOrder
public import TensorTestJetBounds

/-! Every ACTUAL fixed-support test CLM into a real normed target has a DERIVED
finite-order seminorm bound. No norm/finite-order certificate is supplied.
Reuse/adaptation: the separately attributed CompactDistributionOrder proof,
with normSeminorm of an arbitrary target instead of the real line; Mathlib
Apache-2.0 with-seminorm topology and finite-sup calculus. AI Codex
Codex AI. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped Distributions NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_supported_CLM_finite_seminorm_bound
    (K : Compacts E) (L : 𝓓_{K}(E,ℝ) →L[ℝ] F) :
    ∃ (s : Finset ℕ) (C : ℝ≥0), C ≠ 0 ∧ ∀ φ : 𝓓_{K}(E,ℝ),
      ‖L φ‖ ≤ (C : ℝ)*((s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) := by
  let q : Seminorm ℝ 𝓓_{K}(E,ℝ) := (normSeminorm ℝ F).comp L.toLinearMap
  have hq : Continuous q := by
    change Continuous (fun φ => ‖L φ‖)
    exact L.continuous.norm
  obtain ⟨s,C,hC,hbound⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) q hq
  refine ⟨s,C,hC,?_⟩
  intro φ
  convert! hbound φ using 1 <;> simp [q,smul_eq_mul]

theorem exists_supported_CLM_order_seminorm_bound
    (K : Compacts E) (L : 𝓓_{K}(E,ℝ) →L[ℝ] F) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓_{K}(E,ℝ),
      ‖L φ‖ ≤ C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) := by
  obtain ⟨s,C,_hC,hbound⟩ := exists_supported_CLM_finite_seminorm_bound K L
  let r := s.sup id
  have hsup : s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ≤
      (Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) := by
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
      (Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi))
  exact ⟨r,C,C.coe_nonneg,fun φ => (hbound φ).trans
    (mul_le_mul_of_nonneg_left (hsup φ) C.coe_nonneg)⟩

end WeightedCalderon.DistributionRegularity
end
