module
public import PoleCutoffProductJets
public import ScalarMatrixCompactAdjoint
public import Proof.CalderonN.CoordinateJets
import Mathlib.Tactic

/-! Quadratically vanishing matrix coefficients cancel the exact cutoff-jet
loss through order two. The actual divergence formula is bounded by a constant
independent of cutoff radius. Codex AI; attributed calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalarMatrixNegativeDivergence_quadratic_jet_bound
    (a : Fin n → Fin n → E → ℝ)
    (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (x : E)
    (ha : ∀ i j,DifferentiableAt ℝ (a i j) x)
    (B K r : ℝ) (hB : 0≤B) (hK : 0≤K) (hr : 0<r)
    (hval : ∀ i j,|a i j x|≤B*r^2)
    (hder : ∀ i j,|PDE.partialDeriv i (a i j) x|≤B*r)
    (hjet : ∀ j≤2,‖iteratedFDeriv ℝ j u x‖≤K*(r⁻¹)^j) :
    |scalarMatrixNegativeDivergence a u x|≤2*(n : ℝ)^2*B*K := by
  have hgrad (j : Fin n) : |PDE.partialDeriv j u x|≤K*r⁻¹ := by
    have hh := CalderonN.norm_iteratedFDeriv_coordDeriv_le (hu.contDiffAt (x := x)) j 0
    have he : |PDE.partialDeriv j u x|≤‖iteratedFDeriv ℝ 1 u x‖ := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,CalderonN.coordDeriv,
        CalderonN.axis,PDE.partialDeriv] using hh
    exact he.trans (by simpa only [pow_one] using hjet 1 (by omega))
  have hhess (i j : Fin n) :
      |PDE.partialDeriv i (PDE.partialDeriv j u) x|≤K*(r⁻¹)^2 := by
    have hh := CalderonN.norm_iteratedFDeriv_hessian_entry_le (hu.contDiffAt (x := x)) i j 0
    have he : (fun y : E => CalderonN.hessian u y i j)=
        PDE.partialDeriv i (PDE.partialDeriv j u) := by funext y; rfl
    rw [he] at hh
    exact (by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh :
      |PDE.partialDeriv i (PDE.partialDeriv j u) x|≤
        ‖iteratedFDeriv ℝ 2 u x‖).trans (hjet 2 (by omega))
  have hExpansion :
      scalarMatrixNegativeDivergence a u x =
      -(∑ i : Fin n,∑ j : Fin n,
        (PDE.partialDeriv i (a i j) x*PDE.partialDeriv j u x+
          a i j x*PDE.partialDeriv i (PDE.partialDeriv j u) x)) := by
    unfold scalarMatrixNegativeDivergence
    simp only [Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact PDE.partialDeriv_mul (ha i j)
      ((PDE.contDiff_top_partialDeriv hu (i := j)).differentiable (by simp)).differentiableAt
  have ht (i j : Fin n) :
      |PDE.partialDeriv i (a i j) x*PDE.partialDeriv j u x+
        a i j x*PDE.partialDeriv i (PDE.partialDeriv j u) x|≤2*B*K := by
    calc
      _ ≤ |PDE.partialDeriv i (a i j) x*PDE.partialDeriv j u x|+
        |a i j x*PDE.partialDeriv i (PDE.partialDeriv j u) x| := abs_add_le _ _
      _ = |PDE.partialDeriv i (a i j) x| *|PDE.partialDeriv j u x|+
        |a i j x| *|PDE.partialDeriv i (PDE.partialDeriv j u) x| := by rw [abs_mul,abs_mul]
      _ ≤ (B*r)*(K*r⁻¹)+(B*r^2)*(K*(r⁻¹)^2) :=
        add_le_add
          (mul_le_mul (hder i j) (hgrad j) (abs_nonneg _) (by positivity))
          (mul_le_mul (hval i j) (hhess i j) (abs_nonneg _) (by positivity))
      _ = 2*B*K := by field_simp [hr.ne'] <;> ring
  rw [hExpansion,abs_neg]
  calc
    _ ≤ ∑ i : Fin n,|∑ j : Fin n,
        (PDE.partialDeriv i (a i j) x*PDE.partialDeriv j u x+
          a i j x*PDE.partialDeriv i (PDE.partialDeriv j u) x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n,∑ j : Fin n,
        |PDE.partialDeriv i (a i j) x*PDE.partialDeriv j u x+
          a i j x*PDE.partialDeriv i (PDE.partialDeriv j u) x| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,2*B*K :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ht i j))
    _ = 2*(n : ℝ)^2*B*K := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end WeightedCalderon.DistributionRegularity
