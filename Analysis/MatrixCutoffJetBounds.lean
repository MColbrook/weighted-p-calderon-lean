module

public import MatrixCutoffCommutator
public import FiniteFirstOrderJetBounds

/-! The actual matrix cutoff error is a finite first-order operator, so all
its compact jets are controlled by one more true state jet. All constants are
constructed from actual smooth fixed coefficients and compact extrema. The
operator identity and the bound are proved, not supplied as assumptions.
AI-author Codex AI; prior attributed matrix product calculus
and Mathlib higher Leibniz estimates are reused. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set
open CalderonN CalderonN.Elliptic
open scoped ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrixCutoffError_eq_finiteFirstOrder
    (a : Fin n → Fin n → E → ℝ) (χ b : E → ℝ) :
    matrixCutoffError a χ b = finiteFirstOrder
      (fun x => -Lop a χ x)
      (fun j x => (-2 : ℝ) * ∑ i : Fin n, a i j x * pd i χ x) b := by
  funext x
  have hsum : (∑ j : Fin n,
      ((-2 : ℝ) * ∑ i : Fin n, a i j x * pd i χ x) * pd j b x) =
        (-2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          a i j x * pd i χ x * pd j b x := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  simp only [matrixCutoffError,finiteFirstOrder,hsum]
  ring

 theorem exists_matrixCutoffError_compact_jet_bound
    (K : Set E) (hK : IsCompact K)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ), ContDiff ℝ ∞ b →
      ∀ (M : ℝ), 0 ≤ M → ∀ x ∈ K,
        (∀ r ≤ m+1, ‖iteratedFDeriv ℝ r b x‖ ≤ M) →
        ‖iteratedFDeriv ℝ m (matrixCutoffError a χ b) x‖ ≤ C*M := by
  have hL : ContDiff ℝ ∞ (fun x => -Lop a χ x) := by
    change ContDiff ℝ ∞ (fun x => -(∑ i : Fin n,
      pd i (fun y => ∑ j : Fin n, a i j y * pd j χ y) x))
    exact (ContDiff.sum (fun i _ => contDiff_pd
      (ContDiff.sum (fun j _ => (ha i j).mul (contDiff_pd hχ))))).neg
  have hc (j : Fin n) : ContDiff ℝ ∞
      (fun x => (-2 : ℝ) * ∑ i : Fin n, a i j x * pd i χ x) :=
    contDiff_const.mul (ContDiff.sum (fun i _ => (ha i j).mul (contDiff_pd hχ)))
  obtain ⟨C,hC,hbound⟩ := exists_finiteFirstOrder_compact_jet_bound K hK
    (fun x => -Lop a χ x)
    (fun j x => (-2 : ℝ) * ∑ i : Fin n, a i j x * pd i χ x) hL hc m
  refine ⟨C,hC,?_⟩
  intro b hb M hM x hx hjet
  rw [matrixCutoffError_eq_finiteFirstOrder]
  exact hbound b hb M hM x hx hjet


end WeightedCalderon.DistributionRegularity
end
