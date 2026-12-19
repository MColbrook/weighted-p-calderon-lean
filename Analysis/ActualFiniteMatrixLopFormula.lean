module
public import ActualFiniteMatrixWeakClassicalSource
/-! The literal matrix divergence expands using only C1 coefficients
and a C2 scalar. This finite calculus identity is needed for the actual
Holder Dirichlet operator; no infinite smoothness is asserted.
Mathlib genuine Frechet sum/product rules and the pinned CalderonN
coordinate/divergence definitions are reused with attribution.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_finite_matrix_Lop_formula
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ 1 (a i j))
    (v : E → ℝ) (hv : ContDiff ℝ 2 v) (x : E) :
    CalderonN.Elliptic.Lop a v x =
      ∑ i : Fin n,∑ j : Fin n,
        (PDE.partialDeriv i (a i j) x*PDE.partialDeriv j v x+
          a i j x*PDE.partialDeriv i (PDE.partialDeriv j v) x) := by
  have hPart (j : Fin n) : ContDiff ℝ 1 (PDE.partialDeriv j v) := by
    exact (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hRows (i : Fin n) :
      HasFDerivAt (fun y => ∑ j : Fin n,a i j y*PDE.partialDeriv j v y)
        (∑ j : Fin n,(a i j x • fderiv ℝ (PDE.partialDeriv j v) x+
          PDE.partialDeriv j v x • fderiv ℝ (a i j) x)) x := by
    have h := HasFDerivAt.sum (fun (j : Fin n) (_hj : j∈Finset.univ) =>
      (((ha i j).differentiable (by norm_num) x).hasFDerivAt).mul
        (((hPart j).differentiable (by norm_num) x).hasFDerivAt))
    apply h.congr_of_eventuallyEq
    filter_upwards [] with y
    simp only [Finset.sum_apply,Pi.mul_apply]
  unfold CalderonN.Elliptic.Lop
  apply Finset.sum_congr rfl
  intro i hi
  change (fderiv ℝ (fun y => ∑ j : Fin n,a i j y*PDE.partialDeriv j v y) x)
    (EuclideanSpace.single i 1)=_
  rw [(hRows i).fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [PDE.partialDeriv]
  ring

end WeightedCalderon.DistributionRegularity
end
