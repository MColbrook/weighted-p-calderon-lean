module

public import HomogeneousDerivativeInterpolation
public import SobolevClassicalRepresentative

/-!
# Exact homogeneous smooth interpolation, including zero functions

This is source equation (nc-9.6a) in the actual whole-space Sobolev graph norm.
No positive-function or positive-norm assumption remains. The derivative
exponent is 2k/|alpha|, with infinity at order zero. The same constant works
for every smooth compact input and every derivative word through order k.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ} [NeZero n]

theorem lpNorm_pos_of_continuous_nonzero
    (u : ℝ^n → ℝ) (hu : Continuous u) {p : ℝ≥0∞}
    (hm : MemLp u p volume) (hp : p ≠ 0) (hne : u ≠ 0) :
    0 < lpNorm u p volume := by
  by_contra! h
  have hz : lpNorm u p volume = 0 := le_antisymm h lpNorm_nonneg
  have hae : u =ᵐ[volume] 0 := (lpNorm_eq_zero hm hp).mp hz
  have hb : ∀ x, ‖u x‖ ≤ 0 := by
    apply continuous_norm_le_of_ae u hu 0
    filter_upwards [hae] with x hx
    simp only [hx, Pi.zero_apply, norm_zero, le_refl]
  apply hne
  funext x
  exact norm_eq_zero.mp (le_antisymm (hb x) (norm_nonneg _))

theorem exists_homogeneous_smooth_interpolation (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ^n → ℝ)
      (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
      (α : List (Fin n)), α.length ≤ k →
      lpNorm (PDE.iteratedPartialDeriv α u) (derivativeExponent k α.length) volume ≤
        C * (lpNorm u ∞ volume) ^ (1 - (α.length : ℝ) / k) *
          ‖mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu huc‖ ^
            ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hbound⟩ := exists_homogeneous_smooth_derivative_bound (n := n) k hk
  refine ⟨C, hC, fun u hu huc α hα => ?_⟩
  by_cases hz : u = 0
  · subst u
    have hd : PDE.iteratedPartialDeriv α (0 : ℝ^n → ℝ) = 0 := by
      funext x
      exact PDE.iteratedPartialDeriv_zero α x
    rw [hd, lpNorm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg lpNorm_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hmTop : MemLp u ∞ volume := hu.continuous.memLp_of_hasCompactSupport huc
    have hmTwo : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport huc
    have hB : 0 < lpNorm u ∞ volume :=
      lpNorm_pos_of_continuous_nonzero u hu.continuous hmTop (by simp) hz
    have hH : 0 < ‖mkWkpSpaceOnOfContDiff (k := k) (p := 2) (Ω := univ) u hu huc‖ :=
      (lpNorm_pos_of_continuous_nonzero u hu.continuous hmTwo (by norm_num) hz).trans_le
        (by simpa only [PDE.iteratedPartialDeriv] using
          lpNorm_iteratedPartialDeriv_le_actual_smoothGraph hu huc [] (by simp))
    exact hbound u hu huc _ _ hB hH le_rfl le_rfl α hα


end

end WeightedCalderon.Nonlinear
