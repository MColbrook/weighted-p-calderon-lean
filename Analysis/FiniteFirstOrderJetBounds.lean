module

public import CompactProductJetBounds

/-! True finite first-order smooth operator and its compact jet bound.
The coefficient constants are constructed by actual compact extrema and higher
Leibniz estimates; the variable state and its jet cap follow those constants.
AI-author Codex AI. Mathlib calculus (Apache-2.0) and the
attributed actual OpenAICalderon coordinate definitions are reused. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set
open CalderonN CalderonN.Elliptic
open scoped ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def finiteFirstOrder (c₀ : E → ℝ) (c : Fin n → E → ℝ) (b : E → ℝ) (x : E) : ℝ :=
  c₀ x * b x + ∑ j : Fin n, c j x * pd j b x

 theorem exists_finiteFirstOrder_compact_jet_bound
    (K : Set E) (hK : IsCompact K) (c₀ : E → ℝ) (c : Fin n → E → ℝ)
    (hc₀ : ContDiff ℝ ∞ c₀) (hc : ∀ j, ContDiff ℝ ∞ (c j)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ), ContDiff ℝ ∞ b →
      ∀ (M : ℝ), 0 ≤ M → ∀ x ∈ K,
        (∀ r ≤ m+1, ‖iteratedFDeriv ℝ r b x‖ ≤ M) →
        ‖iteratedFDeriv ℝ m (finiteFirstOrder c₀ c b) x‖ ≤ C*M := by
  obtain ⟨C₀,hC₀,hbound₀⟩ := exists_compact_product_jet_bound K hK c₀ hc₀ m
  choose C hC hbound using
    (fun j : Fin n => exists_compact_product_jet_bound K hK (c j) (hc j) m)
  refine ⟨C₀ + ∑ j, C j,add_nonneg hC₀ (Finset.sum_nonneg fun j _ => hC j),?_⟩
  intro b hb M hM x hx hjet
  have hzero : ‖iteratedFDeriv ℝ m (fun y => c₀ y*b y) x‖ ≤ C₀*M :=
    hbound₀ b hb M hM x hx (fun r hr => hjet r (hr.trans (Nat.le_succ m)))
  have hterm (j : Fin n) :
      ‖iteratedFDeriv ℝ m (fun y => c j y * pd j b y) x‖ ≤ C j*M := by
    apply hbound j (pd j b) (contDiff_pd hb) M hM x hx
    intro r hr
    exact (norm_iteratedFDeriv_coordDeriv_le b hb j r x).trans
      (hjet (r+1) (Nat.succ_le_succ hr))
  have heq : finiteFirstOrder c₀ c b =
      (fun y => c₀ y*b y) + (fun y => ∑ j : Fin n, c j y*pd j b y) := rfl
  have hsum : iteratedFDeriv ℝ m
      (fun y => ∑ j : Fin n, c j y*pd j b y) x =
        ∑ j : Fin n, iteratedFDeriv ℝ m (fun y => c j y*pd j b y) x :=
    iteratedFDeriv_fun_sum_apply
      (fun j _ => ((hc j).mul (contDiff_pd hb)).contDiffAt.of_le (by simp))
  rw [heq,iteratedFDeriv_add_apply
    ((hc₀.mul hb).contDiffAt.of_le (by simp))
    ((ContDiff.sum (fun j _ => (hc j).mul (contDiff_pd hb))).contDiffAt.of_le (by simp)),hsum]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (fun y => c₀ y*b y) x‖ +
        ∑ j : Fin n, ‖iteratedFDeriv ℝ m (fun y => c j y*pd j b y) x‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ C₀*M + ∑ j : Fin n, C j*M :=
      add_le_add hzero (Finset.sum_le_sum (fun j _ => hterm j))
    _ = (C₀+∑ j : Fin n, C j)*M := by rw [add_mul,Finset.sum_mul]


end WeightedCalderon.DistributionRegularity
end
