module

public import CompactProductJetBounds
public import Proof.CalderonN.CutoffCommutator

/-! Literal generic symmetric-matrix cutoff error, its true operator identity,
smoothness and actual annular support. Reuses the proved product/germ identities
of OpenAICalderon CutoffCommutator at 606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause and bundled notices (which attributes its upstream anisotropic
calculus), and Mathlib support topology (Apache-2.0). New negative-divergence
assembly: Codex AI. No formal source/error law is assumed. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set Filter
open CalderonN CalderonN.Elliptic
open CalderonN.Elliptic.CutoffCommutator
open scoped ContDiff Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def matrixCutoffError (a : Fin n → Fin n → E → ℝ)
    (χ b : E → ℝ) (x : E) : ℝ :=
  b x * (-Lop a χ x) -
    2 * ∑ i : Fin n, ∑ j : Fin n, a i j x * pd i χ x * pd j b x

 theorem matrix_negative_divergence_cutoff
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (χ b : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b) (x : E) :
    -Lop a (fun y => χ y * b y) x =
      χ x * (-Lop a b x) + matrixCutoffError a χ b x := by
  rw [matrixCutoffError,Lop_mul_symm a ha hs hχ hb]
  ring

 theorem matrixCutoffError_contDiff
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ b : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (matrixCutoffError a χ b) := by
  have hL : ContDiff ℝ ∞ (fun x => -Lop a χ x) := by
    change ContDiff ℝ ∞ (fun x => -(∑ i : Fin n,
      pd i (fun y => ∑ j : Fin n, a i j y * pd j χ y) x))
    exact (ContDiff.sum (fun i _ => contDiff_pd
      (ContDiff.sum (fun j _ => (ha i j).mul (contDiff_pd hχ))))).neg
  exact (hb.mul hL).sub
    (contDiff_const.mul (ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
      ((ha i j).mul (contDiff_pd hχ)).mul (contDiff_pd hb)))))

 theorem matrixCutoffError_eq_zero_of_constant_germ
    (a : Fin n → Fin n → E → ℝ) (χ b : E → ℝ) (x : E) (t : ℝ)
    (h : χ =ᶠ[𝓝 x] fun _ => t) : matrixCutoffError a χ b x = 0 := by
  have hL := Lop_eq_zero_of_eventuallyEq_const a h
  have hd (i : Fin n) : pd i χ x = 0 := pd_eq_zero_of_eventuallyEq_const h i
  simp only [matrixCutoffError,hL,neg_zero,mul_zero,hd,
    zero_mul,Finset.sum_const_zero,sub_zero]

 theorem matrixCutoffError_tsupport_subset_annulus
    (a : Fin n → Fin n → E → ℝ) (χ b : E → ℝ)
    (W : Set E) (hW : IsOpen W)
    (hχW : ∀ x ∈ W, χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    tsupport (matrixCutoffError a χ b) ⊆ tsupport χ \ W := by
  have hs : Function.support (matrixCutoffError a χ b) ⊆ tsupport χ := by
    intro x hx
    by_contra hχ
    exact hx (matrixCutoffError_eq_zero_of_constant_germ a χ b x 0
      (chi_eventuallyEq_zero_of_not_mem_tsupport hχ))
  have hw : Function.support (matrixCutoffError a χ b) ⊆ Wᶜ := by
    intro x hx hxW
    exact hx (matrixCutoffError_eq_zero_of_constant_germ a χ b x 1 (hχW x hxW))
  intro x hx
  exact ⟨closure_minimal hs (isClosed_tsupport χ) hx,
    closure_minimal hw hW.isClosed_compl hx⟩


end WeightedCalderon.DistributionRegularity
end
