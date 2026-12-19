module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Proof.CalderonN.ProductDerivativeWords
public import Proof.CalderonN.EllipticCalculus

/-! Actual finite compact jet bounds for multiplication by a fixed smooth
coefficient and for true coordinate differentiation. Constants precede the
variable function and its pointwise jet bound. Reuse: pinned Mathlib binomial
higher-product and derivative-evaluation estimates (Apache-2.0), and actual
OpenAICalderon coordinate definitions (BSD-3-Clause and bundled notices).
New finite compact assembly: Codex AI. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set
open CalderonN CalderonN.Elliptic
open scoped ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_compact_product_jet_bound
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

 theorem norm_iteratedFDeriv_coordDeriv_le
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) (i : Fin n) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (coordDeriv i b) x‖ ≤
      ‖iteratedFDeriv ℝ (m+1) b x‖ := by
  change ‖iteratedFDeriv ℝ m (fun y => (fderiv ℝ b y) (axis i)) x‖ ≤ _
  have h := norm_iteratedFDeriv_clm_apply_const (c := axis i)
    ((hb.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x))
    (by simp : (m : ℕ∞ω) ≤ ∞)
  simpa [coordDeriv,axis,norm_iteratedFDeriv_fderiv] using h


end WeightedCalderon.DistributionRegularity
end
