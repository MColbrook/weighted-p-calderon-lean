module
public import BoundedHolderOperations
/-! Local bounded Lipschitz-to-Holder calculus on an arbitrary actual set.
Attributed direct adaptation of BoundedHolderOperations.holderWith_of_bounded_lipschitz
by Codex AI; the SAME proof uses only the two actual points in S.
No convexity, extension or PDE hypothesis is hidden. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem holderOnWith_of_bounded_lipschitzOn
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (f : X → F) (S : Set X) (L M a : ℝ≥0) (ha : a≤1)
    (hL : LipschitzOnWith L f S) (hM : ∀ x∈S,‖f x‖≤(M : ℝ)) :
    HolderOnWith (L+2*M) a f S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hPow : 0≤dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hCoefL : (L : ℝ)≤((L+2*M : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  have hCoefM : 2*(M : ℝ)≤((L+2*M : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    exact le_add_of_nonneg_left L.coe_nonneg
  by_cases hsmall : dist x y≤1
  · have hd : dist x y≤dist x y^(a : ℝ) :=
      Real.self_le_rpow_of_le_one dist_nonneg hsmall (by exact_mod_cast ha)
    have hl : ‖f x-f y‖≤(L : ℝ)*dist x y := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy
    exact hl.trans ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right hCoefL hPow))
  · have hbig : 1≤dist x y := (lt_of_not_ge hsmall).le
    have hPow1 : 1≤dist x y^(a : ℝ) := Real.one_le_rpow hbig a.coe_nonneg
    have hn : ‖f x-f y‖≤2*(M : ℝ) :=
      (norm_sub_le _ _).trans (by nlinarith only [hM x hx,hM y hy])
    have hm : 2*(M : ℝ)≤(2*(M : ℝ))*dist x y^(a : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow1
        (show 0≤2*(M : ℝ) by positivity)
    exact hn.trans (hm.trans (mul_le_mul_of_nonneg_right hCoefM hPow))


end WeightedCalderon.CriticalRegularity
