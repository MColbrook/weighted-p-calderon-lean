module

public import CompactProductJetBounds
public import RestrictedJetNormBound

/-! True compact product/projection jet bounds in arbitrary real normed domains.
The product proof is the dimension-free version of this author's already checked
CompactProductJetBounds, using the same actual Mathlib higher Leibniz estimate
and compact maximum. Actual CLM pullback and native test seminorms supply the
remaining bounds; no tensor or distribution continuity estimate is assumed.
AI-author Codex AI; Mathlib calculus/seminorms Apache-2.0. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

 theorem exists_compact_product_jet_bound_general
    (K : Set E) (hK : IsCompact K) (c : E → ℝ)
    (hc : ContDiff ℝ ∞ c) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ), ContDiff ℝ ∞ b →
      ∀ (M : ℝ), 0 ≤ M → ∀ x ∈ K,
        (∀ r ≤ m, ‖iteratedFDeriv ℝ r b x‖ ≤ M) →
        ‖iteratedFDeriv ℝ m (fun y => c y * b y) x‖ ≤ C*M := by
  let S (x : E) := ∑ i ∈ Finset.range (m+1),
    (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖
  have hS : Continuous S := by
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (hc.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C,hC⟩ := hK.bddAbove_image hS.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro b hb M hM x hx hjet
  have hSx : S x ≤ max C 0 :=
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i c x‖ * ‖iteratedFDeriv ℝ (m-i) b x‖ :=
      norm_iteratedFDeriv_mul_le hc hb x (by simp)
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i c x‖ * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hjet (m-i) (Nat.sub_le _ _))
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = S x * M := by rw [Finset.sum_mul]
    _ ≤ max C 0 * M := mul_le_mul_of_nonneg_right hSx hM

theorem norm_iteratedFDeriv_comp_CLM_le
    (P : Z →L[ℝ] E) (hP : ‖P‖ ≤ 1) (b : E → ℝ)
    (hb : ContDiff ℝ ∞ b) (i : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ i (b ∘ P) z‖ ≤ ‖iteratedFDeriv ℝ i b (P z)‖ := by
  rw [P.iteratedFDeriv_comp_right hb z (by simp)]
  have hp : (∏ j : Fin i, ‖P‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg P) (fun _ _ => hP)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _))

theorem supportedTest_jet_le_finiteSup
    (K : Compacts E) (r i : ℕ) (hi : i ≤ r)
    (φ : 𝓓_{K}(E,ℝ)) (x : E) :
    ‖iteratedFDeriv ℝ i (φ : E → ℝ) x‖ ≤
      ((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ := by
  have hs : ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i ≤
      (Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) :=
    Finset.le_sup (Finset.mem_Iic.mpr hi)
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans (hs φ)

end WeightedCalderon.DistributionRegularity
end
