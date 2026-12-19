module
public import ClassicalSymbolCompactPlane
public import CompactPhysicalResidualJets

/-! Actual output-variable Frechet jets of a classical order-one symbol have
one finite-order polynomial frequency budget on its genuine compact set.
This extracts the stated classical seminorms, including the zero covector
derivative isometry. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open WeightedCalderon.DistributionRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem angularMixedJet_covector_zero_norm
    (s : X n → X n → ℂ) (j : ℕ) (y ν : X n) :
    ‖angularMixedJet j 0 s y ν‖=
      ‖iteratedFDeriv ℝ j (fun x : X n => s x ν) y‖ := by
  exact ((continuousMultilinearCurryFin0 ℝ (X n) ℂ).symm).norm_iteratedFDeriv_comp_left (fun x : X n => s x ν) y j

theorem classicalOrderOneSymbol_output_finite_jet_bound
    {V Y : Set (X n)} {s : X n → X n → ℂ}
    (H : CompactClassicalAngularSymbol V Y 1 s) (N : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ y∈Y,∀ ν : X n,∀ j≤N,
      ‖iteratedFDeriv ℝ j (fun x : X n => s x ν) y‖≤B*(1+‖ν‖) := by
  have hJ (j : Fin (N+1)) : ∃ C : ℝ,0<C ∧ ∀ y∈Y,∀ ν : X n,
      ‖iteratedFDeriv ℝ j.val (fun x : X n => s x ν) y‖≤C*(1+‖ν‖) := by
    obtain ⟨C,hC,hBound⟩ := H.remainder 0 j.val 0
    refine ⟨C,hC,fun y hy ν => ?_⟩
    have hh := hBound y hy ν
    simp only [Finset.range_zero,Finset.sum_empty,smul_zero,sub_zero,
      Int.cast_one,Nat.cast_zero,Real.rpow_one] at hh
    rwa [angularMixedJet_covector_zero_norm] at hh
  choose C hC hBound using hJ
  refine ⟨∑ j : Fin (N+1),C j,Finset.sum_nonneg (fun j _ => (hC j).le),?_⟩
  intro y hy ν j hj
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hCi : C i≤∑ j : Fin (N+1),C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  exact (hBound i y hy ν).trans
    (mul_le_mul_of_nonneg_right hCi (by positivity))

end WeightedCalderon.GreenSource
